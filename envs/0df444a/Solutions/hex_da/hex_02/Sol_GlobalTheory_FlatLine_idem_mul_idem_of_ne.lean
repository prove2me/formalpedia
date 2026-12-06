-- Prove2me | solution 1 for GlobalTheory.FlatLine.idem_mul_idem_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:42:19.225775+00:00
-- url     : https://prove2.me/submissions/bf04e8ec-025b-4f75-820d-d6880f54cfe7

import Mathlib
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_d5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameLawsOfModuli
import Definitions.hex_e3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NoCommonZeroIffOfSec
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
import Theorems.hex_e4.hex_84.Thm_GlobalTheory_FlatLine_idem_notMem_iff
import Theorems.hex_02.hex_74.Thm_GlobalTheory_FlatLine_eq_zero_of_forall_prime
import Theorems.hex_af.hex_4a.Thm_Formalism_L2_Pj_CompSplitPfD_cspD_comp_disj
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_ThetaCone_isPrime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatLine
open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.AllWt
  Formalism.L2.Pj.CompSplitPfB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.FlatLine
theorem _root_.solution {Z Z' : Comp Xo c} (h : Z ≠ Z') : idem Z * idem Z' = 0 :=
  funext fun p => funext fun y => eq_zero_of_forall_prime fun q => by
    show idem Z p y * idem Z' p y ∈ q.asIdeal
    by_contra hn
    have h1 := not_or.1 (mt q.isPrime.mul_mem_iff_mem_or_mem.2 hn)
    exact Set.disjoint_left.1 (CompSplitPfD.cspD_comp_disj Xo c Z Z' h) ((idem_notMem_iff Z y q).1 h1.1)
      ((idem_notMem_iff Z' y q).1 h1.2)
end GlobalTheory.FlatLine
