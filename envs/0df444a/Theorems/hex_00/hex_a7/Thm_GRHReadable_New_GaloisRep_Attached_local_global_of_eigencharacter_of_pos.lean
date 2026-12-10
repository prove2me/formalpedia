-- Prove2me | Theorems.hex_00.hex_a7.Thm_GRHReadable_New_GaloisRep_Attached_local_global_of_eigencharacter_of_pos
-- name    : GRHReadable.New.GaloisRep.Attached.local_global_of_eigencharacter_of_pos
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:55:40.368888+00:00
-- url     : https://prove2.me/theorems/00a7bf7f-fffc-5e40-aedf-4eb3cfa54aa4
-- title:
--   GRHReadable.New.GaloisRep.Attached.local_global_of_eigencharacter_of_pos: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finite.GRHReadable.Ideal.GRHReadable.MonoidHom.GRHReadable.New.Patching.GRHReadable.New.Period.GRHReadable.New.QZChar.GRHReadable.Polynomial.GRHReadable.Set.GRHReadable.Set.Finite.GRHReadable.Subgroup.GRHReadable.New`, with `open GRHReadable`, `open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Valued _root_.GRHReadable.Subgroup _root_.Subgroup _root_.WithZero _root_.QuotientGroup _root_.GRHReadable.New.Period _root_.GRHReadable.New.Patching _root_.Fintype _root_.ComplexOrder _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Finite _root_.Finite _root_.GRHReadable.Set.Finite _root_.Set.Finite _root_.Algebra _root_.Ideal.Algebra _root_.GRHReadable.New.QZChar _root_.Int`):
--
--   ```lean
--   lemma GaloisRep.Attached.local_global_of_eigencharacter_of_pos
--       (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
--       [EmbeddedNumberField E] {r : GalRep ℓ E n} {A : ClosurePlace} (he : IsEigenform f.val P)
--       (hr : Attached P r) (hA : IsPlaceOver A w) (s : decompGroup Gal(Ω/E) A)
--       (x : (IsDedekindDomain.HeightOneSpectrum.adicCompletion E w)ˣ) (k : ℕ)
--       (hs_frob : IsFrob A (w.q ^ k) s.val⁻¹) (hx_artin : localArtin Gal(Ω/E) A w x = s)
--       (hx_val : v x.val = WithZero.exp (-k : ℤ)) (hk_pos : 0 < k)
--       (hξ_antitone : Antitone fun i : Fin (card n) ↦ ‖(ξ i x).val‖) :
--       IsFiniteTypeAt r A ∧
--       HasJumpsAt r A (jumps κ (card n)) ∧
--       PolyKillsAt r A s.val (∏ i : Fin (card n), (X - C (ιℓ (ξ i x))))
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace`, `GRHReadable.New.Gf`, `GRHReadable.New.LocField`, `GRHReadable.New.ThePrime`, `GRHReadable.New.instInvolutiveStarFinPlace` and `GRHReadable.New.FinPlace.q` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.ClosurePlace`, `GRHReadable.New.PadicIso`, `GRHReadable.New.Ω` and `GRHReadable.New.IsProGalois` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.CMType`, `GRHReadable.New.IsPlaceOver` and `GRHReadable.New.stdSpace` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.IsFrob`, `GRHReadable.New.WeylIndex`, `GRHReadable.New.decompGroup`, `GRHReadable.New.instIsAlgClosureΩOfCharZero` and `GRHReadable.New.instIsProGaloisAlgEquivOfIsGalois` (definitions bundle `GRHReadableT008` of this split); `GRHReadable.New.EmbeddedNumberField` (definitions bundle `GRHReadableT015` of this split); `GRHReadable.New.WeilData` (definitions bundle `GRHReadableT022` of this split); `GRHReadable.New.localArtin` (definitions bundle `GRHReadableT023` of this split); `GRHReadable.New.torusChar` (definitions bundle `GRHReadableT024` of this split); `GRHReadable.New.IsIwahoriEigen` (definitions bundle `GRHReadableT059` of this split); `GRHReadable.New.Weight` (definitions bundle `GRHReadableT061` of this split); `GRHReadable.New.GalRep`, `GRHReadable.New.GaloisRep.HasJumpsAt`, `GRHReadable.New.GaloisRep.IsFiniteTypeAt` and `GRHReadable.New.GaloisRep.PolyKillsAt` (definitions bundle `GRHReadableT067` of this split); `GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt` (definitions bundle `GRHReadableT068` of this split); `GRHReadable.New.Space.forms` (definitions bundle `GRHReadableT076` of this split); `GRHReadable.New.IsEigenform` and `GRHReadable.New.jumps` (definitions bundle `GRHReadableT083` of this split); `GRHReadable.New.GaloisRep.Attached` (definitions bundle `GRHReadableT116` of this split); `GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ` and `GRHReadable.New.Patching.localFormRep` (definitions bundle `GRHReadableT143` of this split).
--
--   **Used by.** The proofs of `GRHReadable.New.GaloisRep.Attached.isLabelledAt`, `GRHReadable.New.Patching.BaseLevel.map_aevalHecke_valMinAbs_mul_tameTrace` and `GRHReadable.New.Patching.BaseLevel.weightedSum_indDet_mul_tameTrace` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_f3.hex_80.Def_GRHReadableT143

section

attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.instTraceOne𝔸f
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.New.Patching end GRHReadable.New.Patching
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Set.Finite end GRHReadable.Set.Finite
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Valued _root_.GRHReadable.Subgroup _root_.Subgroup _root_.WithZero _root_.QuotientGroup _root_.GRHReadable.New.Period _root_.GRHReadable.New.Patching _root_.Fintype _root_.ComplexOrder _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Finite _root_.Finite _root_.GRHReadable.Set.Finite _root_.Set.Finite _root_.Algebra _root_.Ideal.Algebra _root_.GRHReadable.New.QZChar _root_.Int

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E n : Type} [Field E] [CMType E]
  {w : FinPlace E} [Fintype n] [DecidableEq n]
  {κ : Weight E} {P : FinPlace E → ℂ[X]} {ξ : Fin (card n) → (LocField w)ˣ →* ℂˣ}
  {hw : Star.star w ≠ w} {f : (stdSpace E n).forms κ}

variable [Nonempty n] [WeilData E]

lemma GaloisRep.Attached.local_global_of_eigencharacter_of_pos
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    [EmbeddedNumberField E] {r : GalRep ℓ E n} {A : ClosurePlace} (he : IsEigenform f.val P)
    (hr : Attached P r) (hA : IsPlaceOver A w) (s : decompGroup Gal(Ω/E) A)
    (x : (IsDedekindDomain.HeightOneSpectrum.adicCompletion E w)ˣ) (k : ℕ)
    (hs_frob : IsFrob A (w.q ^ k) s.val⁻¹) (hx_artin : localArtin Gal(Ω/E) A w x = s)
    (hx_val : v x.val = WithZero.exp (-k : ℤ)) (hk_pos : 0 < k)
    (hξ_antitone : Antitone fun i : Fin (card n) ↦ ‖(ξ i x).val‖) :
    IsFiniteTypeAt r A ∧
    HasJumpsAt r A (jumps κ (card n)) ∧
    PolyKillsAt r A s.val (∏ i : Fin (card n), (X - C (ιℓ (ξ i x)))) := by
  sorry

end New

end GRHReadable
end
