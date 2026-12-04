-- Prove2me | solution 1 for Formalism.L2.Col.scaledCoord_mul_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:59:46.701369+00:00
-- url     : https://prove2.me/submissions/809110c6-4b37-493f-9367-9791476866b6

import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Theorems.hex_b0.hex_9c.Thm_Formalism_L2_Col_linearEquiv_apply_eq_sum_columns
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hq0 : (q : E) ≠ 0) {n c : ℕ} (κ κ' : Sp E (n + c) ≃ₗ[E] Sp E (n + c)) (l l' : Fin (n + c)) :
    (κ * κ') (Pi.single l' 1) l * (q : E) ^ (LocE.scE n (fun i => i + 1) l'.1 - LocE.scE n (fun i => i + 1) l.1) =
      ∑ m : Fin (n + c), (κ (Pi.single m 1) l * (q : E) ^ (LocE.scE n (fun i => i + 1) m.1 - LocE.scE n (fun i => i + 1) l.1)) *
        (κ' (Pi.single l' 1) m * (q : E) ^ (LocE.scE n (fun i => i + 1) l'.1 - LocE.scE n (fun i => i + 1) m.1)) := by
  rw [show (κ * κ') (Pi.single l' 1) = κ (κ' (Pi.single l' 1)) from rfl, linearEquiv_apply_eq_sum_columns κ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e : (q : E) ^ (LocE.scE n (fun i => i + 1) l'.1 - LocE.scE n (fun i => i + 1) l.1) =
      (q : E) ^ (LocE.scE n (fun i => i + 1) m.1 - LocE.scE n (fun i => i + 1) l.1) *
        (q : E) ^ (LocE.scE n (fun i => i + 1) l'.1 - LocE.scE n (fun i => i + 1) m.1) := by
    rw [← zpow_add₀ hq0]
    congr 1
    ring
  rw [e]
  ring
end Formalism.L2.Col
