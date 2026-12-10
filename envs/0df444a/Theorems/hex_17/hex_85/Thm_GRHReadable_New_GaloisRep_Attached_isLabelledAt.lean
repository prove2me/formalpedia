-- Prove2me | Theorems.hex_17.hex_85.Thm_GRHReadable_New_GaloisRep_Attached_isLabelledAt
-- name    : GRHReadable.New.GaloisRep.Attached.isLabelledAt
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:55:01.238677+00:00
-- url     : https://prove2.me/theorems/1785becb-1de4-507f-a9b1-0e3be7df3e78
-- title:
--   GRHReadable.New.GaloisRep.Attached.isLabelledAt: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Function.GRHReadable.Ideal.GRHReadable.New.GRHReadable.New.QZChar.GRHReadable.Polynomial.GRHReadable`, with `open GRHReadable`, `open _root_.NumberField _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function _root_.Module _root_.Fin _root_.GRHReadable.New _root_.GRHReadable.New.QZChar`):
--
--   ```lean
--   lemma New.GaloisRep.Attached.isLabelledAt {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E n : Type}
--       [Nonempty n] [Field E] [CMType E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n]
--       {κ : Weight E} {f : Gf E n → WeylIndex n κ.1 → ℂ} {P : FinPlace E → ℂ[X]} {r : GalRep ℓ E n}
--       {w : FinPlace E} {A : ValuationSubring Ω} {hw : star w ≠ w} {K : Type} [Field K]
--       [Algebra (ResField w) K] {T : MulChar K ℂ} [IsFaithfulMulChar K T] {s d : ℕ}
--       {c : (ResField w)[X]} {χ : Fin s → MulChar (ResField w) ℂ} {t : Fin s → ℕ} [WeilData E]
--       (hf : f ∈ (stdSpace E n).forms κ) (he : IsEigenform f P) (hr : Attached P r)
--       (h_prod_label : HasProductLabel f hw T d c χ t) (hA : IsPlaceOver A w) :
--       IsFiniteTypeAt r A ∧
--       HasJumpsAt r A (jumps κ (Fintype.card n)) ∧
--       IsLabelledAt A T d.factorial (PolyKillsAt r A)
--         (c * ∏ l : Fin s, (X - C (charName T (χ l)).val) ^ t l)
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace`, `GRHReadable.New.Gf`, `GRHReadable.New.ResField`, `GRHReadable.New.ThePrime`, `GRHReadable.New.instFiniteResField` and `GRHReadable.New.instInvolutiveStarFinPlace` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.PadicIso` and `GRHReadable.New.Ω` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.CMType`, `GRHReadable.New.IsPlaceOver` and `GRHReadable.New.stdSpace` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.WeylIndex` (definitions bundle `GRHReadableT008` of this split); `GRHReadable.New.EmbeddedNumberField` (definitions bundle `GRHReadableT015` of this split); `GRHReadable.New.WeilData` (definitions bundle `GRHReadableT022` of this split); `GRHReadable.New.IsFaithfulMulChar` (definitions bundle `GRHReadableT031` of this split); `GRHReadable.New.charName` (definitions bundle `GRHReadableT043` of this split); `GRHReadable.New.Weight` (definitions bundle `GRHReadableT061` of this split); `GRHReadable.New.GalRep`, `GRHReadable.New.GaloisRep.HasJumpsAt`, `GRHReadable.New.GaloisRep.IsFiniteTypeAt` and `GRHReadable.New.GaloisRep.PolyKillsAt` (definitions bundle `GRHReadableT067` of this split); `GRHReadable.New.Space.forms` (definitions bundle `GRHReadableT076` of this split); `GRHReadable.New.IsEigenform` and `GRHReadable.New.jumps` (definitions bundle `GRHReadableT083` of this split); `GRHReadable.New.GaloisRep.Attached` (definitions bundle `GRHReadableT116` of this split); `GRHReadable.New.HasProductLabel` (definitions bundle `GRHReadableT124` of this split); `GRHReadable.New.GaloisRep.IsLabelledAt` (definitions bundle `GRHReadableT139` of this split).
--
--   **Used by.** The proofs of `GRHReadable.New.Selmer.isRepOfType_of_hasProductLabel` and `GRHReadable.New.Selmer.normalisedRep_quadratic_on_inertia` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_b8.hex_b8.Def_GRHReadableT124
import Definitions.hex_b7.hex_0a.Def_GRHReadableT139

section

attribute [-instance] _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

section LabelCompatibility

open _root_.NumberField _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function _root_.Module _root_.Fin _root_.GRHReadable.New _root_.GRHReadable.New.QZChar

attribute [local instance low] Fintype.ofFinite

lemma New.GaloisRep.Attached.isLabelledAt {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E n : Type}
    [Nonempty n] [Field E] [CMType E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n]
    {κ : Weight E} {f : Gf E n → WeylIndex n κ.1 → ℂ} {P : FinPlace E → ℂ[X]} {r : GalRep ℓ E n}
    {w : FinPlace E} {A : ValuationSubring Ω} {hw : star w ≠ w} {K : Type} [Field K]
    [Algebra (ResField w) K] {T : MulChar K ℂ} [IsFaithfulMulChar K T] {s d : ℕ}
    {c : (ResField w)[X]} {χ : Fin s → MulChar (ResField w) ℂ} {t : Fin s → ℕ} [WeilData E]
    (hf : f ∈ (stdSpace E n).forms κ) (he : IsEigenform f P) (hr : Attached P r)
    (h_prod_label : HasProductLabel f hw T d c χ t) (hA : IsPlaceOver A w) :
    IsFiniteTypeAt r A ∧
    HasJumpsAt r A (jumps κ (Fintype.card n)) ∧
    IsLabelledAt A T d.factorial (PolyKillsAt r A)
      (c * ∏ l : Fin s, (X - C (charName T (χ l)).val) ^ t l) := by
  sorry

end LabelCompatibility
end GRHReadable
end
