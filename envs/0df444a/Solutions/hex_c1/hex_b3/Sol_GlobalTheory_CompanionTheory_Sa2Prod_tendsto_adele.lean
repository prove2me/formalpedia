-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Sa2Prod.tendsto_adele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:12:29.328134+00:00
-- url     : https://prove2.me/submissions/c48ba85c-140d-4dce-80cd-273bae1959d2

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct
import Theorems.hex_0d.hex_66.Thm_GlobalTheory_CompanionTheory_Sa2Prod_tendsto_fin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 Filter
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Sa2Prod
open GlobalTheory.Published.StrongApprox
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.Sa2Prod
theorem _root_.solution (d : Finset (HeightOneSpectrum (𝓞 F)) → AF F)
    (hd : ∀ T, IsPlacesIdem (Finset.univ : Finset (InfinitePlace F)) T (d T)) (a : AF F) :
    Tendsto (fun T => d T * a) atTop (nhds a) := by
  have h1 : ∀ T, (d T).1 = 1 := fun T => funext fun w => (hd T).1 w (Finset.mem_univ w)
  have h2 := tendsto_fin (fun T => sndA F (d T)) (fun T v hv => (hd T).2.2.1 v hv)
    (fun T v hv => (hd T).2.2.2 v hv) a.2
  have h3 := Filter.Tendsto.prodMk_nhds (tendsto_const_nhds (x := a.1)) h2
  have h3' : Tendsto (fun T => ((a.1, sndA F (d T) * a.2) : AF F)) atTop (nhds a) := h3
  have e : ∀ T, ((a.1, sndA F (d T) * a.2) : AF F) = d T * a := fun T => by
    refine Prod.ext ?_ rfl
    change a.1 = (d T).1 * a.1
    rw [h1, one_mul]
  exact h3'.congr e
end GlobalTheory.CompanionTheory.Sa2Prod
