-- Prove2me | Theorems.hex_15.hex_97.Thm_GlobalTheory_IsomModN_hermLoc_mem
-- name    : GlobalTheory.IsomModN.hermLoc_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:12:30.688871+00:00
-- url     : https://prove2.me/theorems/15970a6b-70ef-5504-bfa7-80db41a77771
-- title:
--   Isom Mod N: herm Loc mem
-- statement:
--   The Isom Mod N construction uses the herm Loc mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsIsometryModPrimePow.lean#L173-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsIsometryModPrimePow.lean#L173-L202

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_ad.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsIsometryModPrimePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory
open IsDedekindDomain GlobalTheory.SelfDualGenus
open scoped Matrix nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.IsomModN
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (G : Matrix (Fin r) (Fin r) E)

theorem GlobalTheory.IsomModN.hermLoc_mem {L : Submodule (𝓞 E) (Fin r → E)} {M : Submodule (𝓞 E) (Fin 1 → E)}
    (h : ∀ x ∈ L, ∀ y ∈ L, (fun _ => herm G x y) ∈ M) {x y : Fin r → LocAlg v}
    (hx : x ∈ locLattice v L) (hy : y ∈ locLattice v L) :
    (fun _ => hermLoc v G x y) ∈ locLattice v M := by sorry
