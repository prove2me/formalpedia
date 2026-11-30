-- Prove2me | Theorems.hex_18.hex_e5.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_Pf_LvEquiv___rTensor_31b50792f3ab
-- name    : P2M_Formalism_MainNotions_N_Ln03_Pf_Pf_LvEquiv___rTensor_31b50792f3ab
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:09:41.847132+00:00
-- url     : https://prove2.me/theorems/18e57e61-d118-46b3-8753-c0e25003de02
-- title:
--   P2 M Formalism Main Notions N Ln03 Pf Pf Lv Equiv   r Tensor 31b50792f3ab: P2 M Formalism Main Notions N Ln03 Pf Pf Lv Equiv   r Tensor 31b50792f3ab
-- statement:
--   The P2 M Formalism Main Notions N Ln03 Pf Pf Lv Equiv   r Tensor 31b50792f3ab construction uses the P2 M Formalism Main Notions N Ln03 Pf Pf Lv Equiv   r Tensor 31b50792f3ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvEquiv.lean#L91-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvEquiv.lean#L91-L105

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_41.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {Lb : LevB W} {hR : Ring9 W} {uZ : ℤ_[PD.p]ˣ} {ιZ : ℤ_[PD.p] →+* O}

theorem P2M_Formalism_MainNotions_N_Ln03_Pf_Pf_LvEquiv___rTensor_31b50792f3ab (s : ℕ) (D : Type) [AddCommGroup D] [Module LL D]
    (a : (ZMod (PD.p ^ (s + 1)))ˣ) (z : KsW W s ⊗[LL] D) :
    Pf_LvEquiv_Φ W s D (LinearMap.rTensor D (precomp LL PD.p s a).toLinearMap z) =
      fun ζ => Pf_LvEquiv_Φ W s D z (powR LL PD.p s a ζ) := by sorry

alias «Formalism».«MainNotions».«N».«Ln03».«Pf».«Pf_LvEquiv_Φ_rTensor» := P2M_Formalism_MainNotions_N_Ln03_Pf_Pf_LvEquiv___rTensor_31b50792f3ab
