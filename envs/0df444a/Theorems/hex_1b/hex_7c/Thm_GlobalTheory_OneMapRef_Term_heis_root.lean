-- Prove2me | Theorems.hex_1b.hex_7c.Thm_GlobalTheory_OneMapRef_Term_heis_root
-- name    : GlobalTheory.OneMapRef.Term.heis_root
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:46:09.409319+00:00
-- url     : https://prove2.me/theorems/1b7c1b7a-30f2-57d4-a449-20d317d9aead
-- title:
--   Term: heis root
-- statement:
--   The Term construction uses the heis root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OmegaFormSignIndependent.lean#L304-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OmegaFormSignIndependent.lean#L304-L389

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_b7.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateModelSameThetaFunctions
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrthonormalNegFirstFamilyFrameCartanMove
import Definitions.hex_2f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormIntegrality
import Definitions.hex_b5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormSignExists
import Definitions.hex_32.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitFinitePointMovesVacuumToProjectionStatement
import Definitions.hex_9a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormPeriodRelation
import Definitions.hex_a7.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicThetaOfTestFunctionExistsLawsFockVectorsStatement
import Definitions.hex_bb.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsLatticeVacuumIffSignedRationalFixed
import Definitions.hex_7d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeLatticeVacuumTransport
import Definitions.hex_c0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionFixesLevelVectorUpToUnit
import Definitions.hex_98.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HostElementIdempotentModTwo
import Definitions.hex_f4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatch
import Definitions.hex_14.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RdUEqConstMulClsSum
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_00.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormSignIndependent
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
open GlobalTheory GlobalTheory.OneMapRef GlobalTheory.OneMapRef.Term
open GlobalTheory.Ker GlobalTheory.TensLatMove
variable {D : D7} {S T : HSp D}
set_option maxHeartbeats 1600000

theorem GlobalTheory.OneMapRef.Term.heis_root (C : Ctx S T) {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H}
    {h : GA D S} {g : GA D T} {Λ : Lt D.host.E S.rank} (hΛ : Λ ∈ Vset D.host.E S.rank 1)
    (hmv : IsMov (fmtC S h) (stdL D.host.E S.rank) Λ) (hL : SelfD C.X (latG T g)) {f : WO S T → ℂ}
    (hf : ∀ u ∈ hatA S T (tens Λ (latG T g)), heisO C.ψ S T (2 • u) f = f)
    {ι mk : Dw.La →ₗ[𝓞 D.host.E] (Fin T.rank → D.host.E)} (hι : ∀ a, ι a ∈ latG T 1) (hmk : ∀ a, mk a ∈ latG T g)
    (hm : MarkAd (T := T) rfl l ι g mk) {N k B : ℕ} (hN : l.M ∣ N)
    (hN' : Ideal.span {(N : 𝓞 D.host.E)} • stdL D.host.E S.rank ≤ Λ) (hk : Nat.Coprime k l.M)
    (hk' : Ideal.span {(k : 𝓞 D.host.E)} • stdL D.host.E S.rank ≤ Λ) (hB : B ≠ 0) {e : Formalism.L2.Theta.AE D}
    {P : Finset (Pl D.host.E)} (he : IsIdemSum e P) (hP : ∀ PP ∈ P, (B : 𝓞 D.host.E) ∉ PP.asIdeal) (hs : SuppAt e S h)
    {Y₀ Y : (Fin S.rank → LevQ Dw l) → Matrix (Fin S.rank) (Fin T.rank) D.host.E}
    (hY₀ : IsRoots l (latG T 1) ι l.M Y₀) (hY : IsRoots l (latG T g) mk N Y) {q : Fin S.rank → LevQ Dw l}
    (hq : ∀ b, (B : 𝓞 D.host.E) • q b = 0) :
    heisO C.ψ S T (actO S T h g (finW S T (Y₀ q))) f = heisO C.ψ S T (finW S T (Y q)) f := by sorry
