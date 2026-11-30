-- Prove2me | Theorems.hex_36.hex_4f.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UGen_univGenCore_of__f0af4877a93c
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_UGen_univGenCore_of__f0af4877a93c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:19:15.559662+00:00
-- url     : https://prove2.me/theorems/364f105d-9ae6-514d-b6f3-a185f5f27910
-- title:
--   P2 M Formalism Main Notions Unused Slot80 UGen univ Gen Core of  f0af4877a93c: P2 M Formalism Main Notions Unused Slot80 UGen univ Gen Core of  f0af4877a93c
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 UGen univ Gen Core of  f0af4877a93c construction uses the P2 M Formalism Main Notions Unused Slot80 UGen univ Gen Core of  f0af4877a93c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SingleMemSpan.lean#L29-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SingleMemSpan.lean#L29-L227

import Definitions.hex_f6.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_InFr1OfPi0Lam
import Definitions.hex_55.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_SingleMemSpan
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UGen
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
local notation "aev" => Polynomial.aeval (AlgHom.toLinearMap (W.γE W.gam) : Module.End O W.EE)

theorem P2M_Formalism_MainNotions_UnusedSlot80_UGen_univGenCore_of__f0af4877a93c [IsDomain O] [IsPrincipalIdealRing O] [NeZero n]
    [IsAdicComplete (Ideal.span {((PD.p : ℕ) : O)}) O] [Fintype (K →ₐ[Qp] LL)]
    (hinj : Function.Injective (algebraMap O LL))
    (hO2 : ∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x)
    (hpu : ¬ IsUnit ((PD.p : ℕ) : O))
    (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (hKL : KillerLevCore W) (hS : PsStable W)
    (hRAT : CutU.RATCore W)
    (hInv : ∀ (A : ArcP n) (c : ZMod n), c ∈ A.cuts → ∀ s < A.len c, InvLevAt W s)
    (hFin : FinLev W) : Formalism.MainNotions.UnusedSlot80.UnivC.UnivGenCore PD W := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«UGen».«univGenCore_of'» := P2M_Formalism_MainNotions_UnusedSlot80_UGen_univGenCore_of__f0af4877a93c
