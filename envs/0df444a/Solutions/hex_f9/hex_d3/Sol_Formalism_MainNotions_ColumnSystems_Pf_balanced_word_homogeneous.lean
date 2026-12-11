-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.balanced_word_homogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:26:43.045581+00:00
-- url     : https://prove2.me/submissions/355c0fa8-e13c-4793-9755-9b9f539138f3

import Definitions.hex_4f.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialWeightedHomogeneous
import Definitions.hex_b7.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SymFamilyWordEqHeadMulMonomial
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_25.hex_cd.Thm_Formalism_MainNotions_ColumnSystems_Pf_HomW_pow
import Theorems.hex_a7.hex_10.Thm_Formalism_MainNotions_ColumnSystems_Pf_HomW_prod
import Theorems.hex_1a.hex_2a.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsFac_pow
import Theorems.hex_10.hex_fe.Thm_Formalism_MainNotions_ColumnSystems_Pf_SoftOK_pow
import Theorems.hex_ef.hex_0d.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_pow
import Theorems.hex_78.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_prod
import Theorems.hex_56.hex_f2.Thm_Formalism_MainNotions_ColumnSystems_Pf_gen_wh
import Theorems.hex_74.hex_3f.Thm_Formalism_MainNotions_ColumnSystems_Pf_wh_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
attribute [local instance] ColSys.fin
variable {C0 Cde CE1 CE2 mu E : ℝ} {X : Loc} [NeZero X.m] {O : Type} [CommRing O] [IsDomain O] {β : GlobalTheory X}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (L : LvDat C0 CE1 CE2 mu X β) (G : ∀ j, MvPolynomial (Fin (2 * segS X.TT j + 1) × Fin X.m) (KK O))
    (hGpol : ∀ j, G j ∈ Pol (KK O) X.m (L.LL j).deg) :
    BalHom O C0 CE1 CE2 X β (fun j => L.word O j (G j)) := by
  intro j ω' ωL hb
  refine gen_wh O X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) mu (β j) ω' ωL hb.1 hb.2.1 hb.2.2
    (L.lv j) (L.jp j) (L.ok j) (G j) (hGpol j) _ ?_
  have h := IsWeightedHomogeneous.prod Finset.univ
    (fun c => (MvPolynomial.X (xiVar (2 * segS X.TT j + 1) X.m (BDk C0 CE1 CE2 mu X β j).T.t c) :
      MvPolynomial (BVar (2 * segS X.TT j + 1) X.m (BDk C0 CE1 CE2 mu X β j).T.t) (KK O)) ^ L.γ j c) _
    (fun c _ => (isWeightedHomogeneous_X (KK O) ω' _).pow (L.γ j c))
  refine wh_congr h ?_
  rw [← L.hγ j, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_eq_mul]
  congr 1
  exact hb.1 _ _
end Formalism.MainNotions.ColumnSystems.Pf
