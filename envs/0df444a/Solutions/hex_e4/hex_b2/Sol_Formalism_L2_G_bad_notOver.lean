-- Prove2me | solution 1 for Formalism.L2.G.bad_notOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T18:42:58.438898+00:00
-- url     : https://prove2.me/submissions/21cac3ca-f8e6-4b67-9b1b-84c21862f764

import Definitions.hex_53.hex_10.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtRec
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_c0.hex_2e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IntSplitOf
import Definitions.hex_cb.hex_db.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOneRec
import Theorems.hex_5f.hex_87.Thm_Formalism_L2_G_natCast_notMem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.BasicNotions.factResChar
variable {D : D7} (X : Formalism.L2.Herm.Herm0 D)
namespace Formalism.L2.G
theorem _root_.solution (u : D.what₂.Word) (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    (w' : HeightOneSpectrum (𝓞 D.host.F)) (hw : w' ∈ badG D) : ((D.what₂.places.resChar w : ℕ) : 𝓞 D.host.F) ∉ w'.asIdeal := by
  intro hv
  have hp : (D.what₂.places.resChar w).Prime := hg.1
  have hg' : ∀ i, ¬ D.what₂.places.resChar w ∣ D.host.g i := fun i hd =>
    hg.2.2.2.2.1 (((Nat.prime_dvd_prime_iff_eq hp (D.host.g_prime i)).1 hd) ▸ D.host.g_level i)
  rcases hw with h | h
  · exact natCast_notMem _ hp hv (hg' 0) h
  · exact natCast_notMem _ hp hv (hg' 1) h
end Formalism.L2.G
