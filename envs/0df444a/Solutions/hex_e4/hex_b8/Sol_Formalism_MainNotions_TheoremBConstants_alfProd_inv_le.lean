-- Prove2me | solution 1 for Formalism.MainNotions.TheoremBConstants.alfProd_inv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:09:28.672955+00:00
-- url     : https://prove2.me/submissions/686e1494-71f3-4591-9b8a-78e4e3fc7e02

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_96.hex_ed.Def_Formalism_FlagUnipotentLattices_BlockMinorAbsoluteFromExplicit
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Theorems.hex_de.hex_4c.Thm_Formalism_MainNotions_TheoremBConstants_alf_inv_le
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_80.hex_66.Thm_Formalism_MainNotions_BesselShellMomentBounds_alf_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TheoremBConstants
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BesselShellMomentBounds
variable (D : D7)
namespace Formalism.MainNotions.TheoremBConstants
theorem _root_.solution (Rd : ℝ) (hRd1 : 1 ≤ Rd) (hRd : D.host.rdE ≤ Rd) (n : ℕ) (hn : n ≤ D.R.rS + 1) :
    (((∏ i : Fin n, alf D i) ^ 2) ^ 2)⁻¹ ≤ Rd ^ ((2 * D.R.rS + 2) ^ 2) := by
  have h1 : (∏ i : Fin n, alf D i)⁻¹ ≤ Rd ^ (D.R.rS * n) := by
    rw [← Finset.prod_inv_distrib]
    calc ∏ i : Fin n, (alf D i)⁻¹ ≤ ∏ _i : Fin n, Rd ^ D.R.rS :=
          Finset.prod_le_prod (fun i _ => (inv_pos.2 (alf_pos D i)).le)
            (fun i _ => alf_inv_le D Rd hRd1 hRd i (by have := i.2; omega))
      _ = Rd ^ (D.R.rS * n) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have h0 : 0 ≤ (∏ i : Fin n, alf D i)⁻¹ := inv_nonneg.2 (Finset.prod_nonneg fun i _ => (alf_pos D i).le)
  calc (((∏ i : Fin n, alf D i) ^ 2) ^ 2)⁻¹ = ((∏ i : Fin n, alf D i)⁻¹) ^ 4 := by
        rw [← pow_mul, inv_pow]
    _ ≤ (Rd ^ (D.R.rS * n)) ^ 4 := pow_le_pow_left₀ h0 h1 4
    _ = Rd ^ (D.R.rS * n * 4) := by rw [← pow_mul]
    _ ≤ Rd ^ ((2 * D.R.rS + 2) ^ 2) := pow_le_pow_right₀ hRd1 (by nlinarith)
end Formalism.MainNotions.TheoremBConstants
