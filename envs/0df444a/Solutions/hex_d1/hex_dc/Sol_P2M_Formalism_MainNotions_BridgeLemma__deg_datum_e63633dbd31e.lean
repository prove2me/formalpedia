-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__deg_datum_e63633dbd31e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:25:27.275352+00:00
-- url     : https://prove2.me/submissions/c2bc3bff-55bb-4980-9958-eee0455e74ec

import Definitions.hex_fd.hex_75.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DegIsFdegCayley
import Definitions.hex_17.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DegreeL2RangeHypothesis
import Theorems.hex_19.hex_14.Thm_P2M_Formalism_MainNotions_BridgeLemma__deg_fdegOf_b905aa8d2c04
import Theorems.hex_18.hex_b4.Thm_P2M_Formalism_MainNotions_BridgeLemma__deg_fdegOf_smul_0b6d3ed1c7e0
import Theorems.hex_3a.hex_48.Thm_P2M_Formalism_MainNotions_BridgeLemma__deg_isFdeg_cayley_cfce54082bda


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma MeasureTheory
open scoped InnerProductSpace ENNReal
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (D : D7) {W : LocW D.R.k D.R.rS} {ν : Fin (2 * D.R.rS + D.R.k + 1) → ℝ} {A : LocS W}
    (hA : GoodS D ν A) : ∃ P : MatKR D.R.k D.R.rS, IsDS (epsSH D.R) ν (fun g => A.σ (P⁻¹ * g * P)) ∧
      ∀ v : A.H, v ≠ 0 → fdegOf (Formalism.REAL.muG (epsSH D.R)) (fun g => A.σ (P⁻¹ * g * P)) v =
        ((D.s.cdScale _ (epsSH D.R) : NNReal) : ℝ) * A.deg := by
  obtain ⟨_, ⟨P', hP', hDS⟩, _, _, _, _, _, _, _, _, P, hP, hF⟩ := hA
  refine ⟨P', hDS, fun v hv => ?_⟩
  have h1 := deg_isFdeg_cayley _ A.σ P P' hP hP'.1 hDS.2.2.1 A.deg hF
  rw [deg_fdegOf_smul (D.s.cdScale _ (epsSH D.R)) (D.s.cdScale_pos _ _), deg_fdegOf _ _ A.deg v h1 hv]
end Formalism.MainNotions.BridgeLemma₂
