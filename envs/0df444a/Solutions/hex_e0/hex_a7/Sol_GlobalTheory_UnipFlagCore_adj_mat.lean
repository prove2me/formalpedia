-- Prove2me | solution 1 for GlobalTheory.UnipFlagCore.adj_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:56:13.359131+00:00
-- url     : https://prove2.me/submissions/78e2b25e-71a3-4feb-ac51-536fd3594dc3

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CocompactOfMemIffAdelic
import Theorems.hex_13.hex_03.Thm_GlobalTheory_UnipFlagCore_adj_mul_self_iff
import Theorems.hex_59.hex_f6.Thm_GlobalTheory_AutFunCompare_adj_mul_self_iff
import Theorems.hex_7b.hex_fa.Thm_GlobalTheory_AutFunCompare_inclA_injective
import Theorems.hex_f9.hex_59.Thm_GlobalTheory_AutFunCompare_tens_cocompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GlobalTheory GlobalTheory.UnipFlagCore
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.AutFunCompare (tens_cocompact inclA_injective)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
variable (hσ : ∀ x, σ (σ x) = x) (hJ : IsHermND σ J)
include hσ hJ
namespace GlobalTheory.UnipFlagCore
theorem _root_.solution (g : HA (AF F) σ J) : adj σ J (HA.mat _ σ J g).1 = (HA.mat _ σ J g⁻¹).1 := by
  have h := (adj_mul_self_iff hσ hJ g.1).2 g.2
  exact (Units.inv_eq_of_mul_eq_one_left h).symm
end GlobalTheory.UnipFlagCore
