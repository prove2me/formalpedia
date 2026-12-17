-- Prove2me | Theorems.hex_09.hex_e5.Thm_GlobalTheory_DetMet_expo_det
-- name    : GlobalTheory.DetMet.expo_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:23:31.860571+00:00
-- url     : https://prove2.me/theorems/09e5ac72-8fea-5090-9f02-f7c3145a9d08
-- title:
--   Det Met: expo det
-- statement:
--   The Det Met construction uses the expo det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicHeightOffBoundaryDecomposition.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicHeightOffBoundaryDecomposition.lean#L55-L59

import Mathlib
import Definitions.hex_c9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightWeightRootChange
import Definitions.hex_9a.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLgOfDetSymSubLe
import Definitions.hex_21.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierRatioLocalNorm
import Definitions.hex_d2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeightOffBoundaryDecomposition
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Cartier CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Toroidal GlobalTheory.CxPts
open scoped Classical
open GlobalTheory GlobalTheory.DetMet

theorem GlobalTheory.DetMet.expo_det {D : D7} (O : Setup D) (a : ℕ → Bool) (R : Option ℝ) (τ : D.what₂.Tau) :
    expo O.S.Dw (detSym O.S.Dw a R (DV.tauEmb D τ)) = ∑ i : Fin O.N, O.ex (τ, i) := by sorry
