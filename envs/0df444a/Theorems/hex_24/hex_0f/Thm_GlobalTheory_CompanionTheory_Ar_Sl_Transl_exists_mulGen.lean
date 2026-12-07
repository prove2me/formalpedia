-- Prove2me | Theorems.hex_24.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_exists_mulGen
-- name    : GlobalTheory.CompanionTheory.Ar.Sl.Transl.exists_mulGen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:22:07.789784+00:00
-- url     : https://prove2.me/theorems/240fe5c7-9616-55b6-93a4-decd1a3ba176
-- title:
--   Transl: exists mul Gen
-- statement:
--   The Transl construction uses the exists mul Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorsionFieldExtensionExists.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorsionFieldExtensionExists.lean#L28-L33

import Mathlib
import Definitions.hex_fb.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SumMulFG
import Definitions.hex_be.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueUniqueBaseChangeStatement
import Definitions.hex_7b.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueLineBundleSectionStatement
import Definitions.hex_b5.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TheoremOfCubeSectionValueStatement
import Definitions.hex_f3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundlePullbackGeneratorStatement
import Definitions.hex_91.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteGroupSchemeSumExtensionStatement
import Definitions.hex_9b.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuesIdentityPowerRelationStatement
import Definitions.hex_ec.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionFieldExtensionExists
import Theorems.hex_57.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsExist_exists_mulGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Transl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Transl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.CompanionTheory.Ar.Sl.Transl.exists_mulGen (D : PPData H L) (th : Out.H0 D.t.PP.L 1) (N : ℕ) (hN : 1 ≤ N) :
    ∃ w : LB.Gen (LB.LinComb D.t.PP.L (K := Fin 2) ![((𝟙 D.t.G : D.t.G ⟶ D.t.G) ^ N).left, 𝟙 D.t.G.left] ![1, -((N : ℤ) ^ 2)]),
      w.IsGen := by sorry
