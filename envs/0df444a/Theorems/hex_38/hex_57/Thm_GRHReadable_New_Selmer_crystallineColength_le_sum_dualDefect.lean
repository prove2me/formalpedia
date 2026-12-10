-- Prove2me | Theorems.hex_38.hex_57.Thm_GRHReadable_New_Selmer_crystallineColength_le_sum_dualDefect
-- name    : GRHReadable.New.Selmer.crystallineColength_le_sum_dualDefect
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:10:53.931812+00:00
-- url     : https://prove2.me/theorems/3857d7c6-c3c8-5de3-8258-c1f0a9e14d76
-- title:
--   GRHReadable.New.Selmer.crystallineColength_le_sum_dualDefect: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.New.CoeffRing.GRHReadable.New.Lift.GRHReadable.New.Period.GRHReadable.Polynomial.GRHReadable.New.Selmer`, with `open GRHReadable`, `open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.Module _root_.Matrix.Module _root_.Filter _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.CoeffRing`, `open _root_.IsDiscreteValuationRing (addVal)`, `open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift in`):
--
--   ```lean
--   lemma crystallineColength_le_sum_dualDefect [Fintype Y] {u : Y → AbsGal D →* Matrix n n O}
--       {ρ : AbsGal D →* Matrix r r O}
--       {F : ∀ v : placesDividing D.E ℓ, Filter (decompGroup (AbsGal D) (placeOver v.1))}
--       {C : ∀ v : placesDividing D.E ℓ, decompGroup (AbsGal D) (placeOver v.1) → O[X] → Prop}
--       {U : placesDividing D.E ℓ → (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
--       (hu : ∀ (v : placesDividing D.E ℓ) (x : Y), InClass (F v) (C v) (U v) (localLattice (u x) v))
--       (hρ : ∀ v : placesDividing D.E ℓ, InClass (F v) (C v) (U v) (localLattice ρ v)) (M : ℕ) :
--       crystallineColength ρ u M ≤ ∑ v : placesDividing D.E ℓ,
--         dualDefect (InClass (F v) (C v) (U v)) (localLattice ρ v).tateDual
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace` and `GRHReadable.New.ThePrime` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.Ω` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions` (definitions bundle `GRHReadableT007` of this split); `GRHReadable.New.decompGroup` (definitions bundle `GRHReadableT008` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.placeOver` and `GRHReadable.New.EmbeddedNumberField` (definitions bundle `GRHReadableT015` of this split); `GRHReadable.New.CoeffRing` (definitions bundle `GRHReadableT032` of this split); `GRHReadable.New.PadicIntegerRing` (definitions bundle `GRHReadableT036` of this split); `GRHReadable.New.placesDividing` (definitions bundle `GRHReadableT046` of this split); `GRHReadable.New.CMFieldWithRoot5040` (definitions bundle `GRHReadableT049` of this split); `GRHReadable.New.instFintypeElemFinPlacePlacesDividing` (definitions bundle `GRHReadableT065` of this split); `GRHReadable.New.Lift.InClass` (definitions bundle `GRHReadableT066` of this split); `GRHReadable.New.GaloisRep.PadicPlaceEmbedding` (definitions bundle `GRHReadableT067` of this split); `GRHReadable.New.Lift.dualDefect` and `GRHReadable.New.Lift.GalLattice.tateDual` (definitions bundle `GRHReadableT089` of this split); `GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars` (definitions bundle `GRHReadableT093` of this split); `GRHReadable.New.Data` and `GRHReadable.New.Data.E` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.Selmer.AbsGal` and `GRHReadable.New.Selmer.instCMFieldWithRoot5040E` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Selmer.crystallineColength` and `GRHReadable.New.Selmer.localChart` (definitions bundle `GRHReadableT167` of this split); `GRHReadable.New.Selmer.localLattice` (definitions bundle `GRHReadableT176` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Selmer.exists_length_le_loss_add_crystallineSelmerLength` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_4e.hex_fe.Def_GRHReadableT176

section

attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.CoeffRing end GRHReadable.New.CoeffRing
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New.Selmer

section RibetElement

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.Module _root_.Matrix.Module _root_.Filter _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.CoeffRing

open _root_.IsDiscreteValuationRing (addVal)

variable {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P}
  {K Y n r : Type} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
  {t ν : ℕ} {w : K → FinPlace D.E} {τ φ : K → AbsGal D} {O : CoeffRing ℓ}

variable [PadicIso ℓ]

omit [PadicIso ℓ] in
open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift in
lemma crystallineColength_le_sum_dualDefect [Fintype Y] {u : Y → AbsGal D →* Matrix n n O}
    {ρ : AbsGal D →* Matrix r r O}
    {F : ∀ v : placesDividing D.E ℓ, Filter (decompGroup (AbsGal D) (placeOver v.1))}
    {C : ∀ v : placesDividing D.E ℓ, decompGroup (AbsGal D) (placeOver v.1) → O[X] → Prop}
    {U : placesDividing D.E ℓ → (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (hu : ∀ (v : placesDividing D.E ℓ) (x : Y), InClass (F v) (C v) (U v) (localLattice (u x) v))
    (hρ : ∀ v : placesDividing D.E ℓ, InClass (F v) (C v) (U v) (localLattice ρ v)) (M : ℕ) :
    crystallineColength ρ u M ≤ ∑ v : placesDividing D.E ℓ,
      dualDefect (InClass (F v) (C v) (U v)) (localLattice ρ v).tateDual := by
  sorry

end RibetElement

end New.Selmer
end GRHReadable
end
