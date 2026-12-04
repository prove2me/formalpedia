-- Prove2me | solution 1 for Formalism.L2.Col.rlt_isCompact_MS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:28:05.259585+00:00
-- url     : https://prove2.me/submissions/c1a74287-327d-4481-b094-bf0ec0ac5094

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_5e.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlobApprox
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Theorems.hex_ec.hex_b9.Thm_Formalism_L2_Col_rlt_isCompact_intAf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct Valued RestrictedProduct Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS oToS frGL intGL)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
attribute [local instance] rlt_top rlt_topRing adeles_t2Space
namespace Formalism.L2.Col
theorem _root_.solution : IsCompact {A : Matrix (Fin n) (Fin n) 𝒜 | ∀ i j, A i j ∈ Formalism.L2.Herm.intAf F E} := by
  have h : {A : Matrix (Fin n) (Fin n) 𝒜 | ∀ i j, A i j ∈ Formalism.L2.Herm.intAf F E} =
      Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin n => (Formalism.L2.Herm.intAf F E : Set 𝒜) := by
    ext A
    exact ⟨fun hA i _ j _ => hA i j, fun hA i j => hA i (Set.mem_univ _) j (Set.mem_univ _)⟩
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => rlt_isCompact_intAf
end Formalism.L2.Col
