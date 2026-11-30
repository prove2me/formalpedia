-- Prove2me | Theorems.hex_16.hex_ec.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_modulus_det_eq_one
-- name    : GlobalTheory.CompanionTheory.SatakeBound.LargeLattice.modulus_det_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:51:59.186332+00:00
-- url     : https://prove2.me/theorems/16ec2d36-0804-5e3a-ab13-ffb8bb5bc754
-- title:
--   Large Lattice: modulus det eq one
-- statement:
--   The Large Lattice construction uses the modulus det eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfDiv.lean#L156-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfDiv.lean#L156-L164

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_1a.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.SatakeBound.LargeLattice.modulus_det_eq_one {m : ℕ} (h : GL (Fin m) F)
    (h₁ : ∀ a b, (h : Matrix (Fin m) (Fin m) F) a b ∈ 𝒪[F])
    (h₂ : ∀ a b, ((h⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) a b ∈ 𝒪[F]) :
    Measures.modulus (h : Matrix (Fin m) (Fin m) F).det = 1 := by sorry
