-- Prove2me | solution 1 for Formalism.L2.Col.clS_phi_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:17:52.220179+00:00
-- url     : https://prove2.me/submissions/6348a41b-08d1-4081-8525-619f35053d2f

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula
import Theorems.hex_e2.hex_ee.Thm_Formalism_L2_Col_clS_bd_int
import Theorems.hex_46.hex_2b.Thm_Formalism_L2_Col_clS_bd_mul
import Theorems.hex_1c.hex_26.Thm_Formalism_L2_Col_clS_bd_sum
import Theorems.hex_49.hex_56.Thm_Formalism_L2_Col_clS_M_bd
import Theorems.hex_61.hex_43.Thm_Formalism_L2_Col_ciIntAt_zero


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
open Classical
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {n' n c : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {a e : ℕ} {y : HomE E n' n} (hy : ∀ s l, IntAt P ((q : E) ^ a * y (Pi.single s 1) l))
    {r : Sp E (n' + (c + 1)) ≃ₗ[E] Sp E (n' + (c + 1))} (hre : ∀ s s', IntAt P ((q : E) ^ e * r (Pi.single s 1) s'))
    {t : Loc.FC n' (c + 1) n c → E} (p : Loc.FC n' (c + 1) n c)
    (ht : ∀ p' : Loc.FC n' (c + 1) n c, p'.1.2.1 - n' < p.1.2.1 - n' → IntAt P ((q : E) ^ (a + (p'.1.2.1 - n' + 1) * e) * t p')) :
    IntAt P ((q : E) ^ (a + (p.1.2.1 - n' + 1) * e) * clS_phi y r t p) := by
  unfold clS_phi
  refine clS_bd_sum _ _ fun s' _ => ?_
  split_ifs with h
  · have h0 : n' ≤ p.1.2.1 := p.2.1
    have h1 := clS_bd_mul (hre p.1.2 s') (clS_M_bd hy ht s' (by omega) p.1.1)
    have e1 : e + (a + (p.1.2.1 - n') * e) = a + (p.1.2.1 - n' + 1) * e := by ring
    rwa [e1] at h1
  · exact clS_bd_int _ ciIntAt_zero
end Formalism.L2.Col
