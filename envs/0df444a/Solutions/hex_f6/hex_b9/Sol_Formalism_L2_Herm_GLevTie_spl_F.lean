-- Prove2me | solution 1 for Formalism.L2.Herm.GLevTie.spl_F
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:49:36.222953+00:00
-- url     : https://prove2.me/submissions/36cad631-2e6e-4460-be76-df37363722d2

import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_d3.hex_a3.Def_Formalism_LocalToGlobal_HermitianColumns_CompletionIntegersIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Herm
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι : Type} [Fintype ι] {hc : ι → HCParam R} {C : ColumnChain R ι hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
namespace Formalism.L2.Herm
namespace GLevTie
theorem _root_.solution {L : ColLevel R F E sp gp C A clsLat} {p : ℕ} {G : Formalism.MainNotions.G.GAtP p} (X : GLevTie L G)
    (w : HeightOneSpectrum (𝓞 F)) (h : ((p : ℕ) : 𝓞 F) ∈ w.asIdeal) (a : F) :
    (X.spl w h (inclE (F := F) (w.adicCompletion F) (algebraMap F E a))).1 = algebraMap F (w.adicCompletion F) a := by
  have : inclE (F := F) (w.adicCompletion F) (algebraMap F E a) =
      (1 : E) ⊗ₜ[F] (algebraMap F (w.adicCompletion F) a) := by
    show (algebraMap F E a) ⊗ₜ[F] (1 : w.adicCompletion F) = _
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
  rw [this, X.spl_alg]
end GLevTie
end Formalism.L2.Herm
