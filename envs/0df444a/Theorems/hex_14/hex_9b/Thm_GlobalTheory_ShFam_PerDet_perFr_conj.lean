-- Prove2me | Theorems.hex_14.hex_9b.Thm_GlobalTheory_ShFam_PerDet_perFr_conj
-- name    : GlobalTheory.ShFam.PerDet.perFr_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:31:35.873526+00:00
-- url     : https://prove2.me/theorems/149b039b-71f2-5d05-89cd-cf0b3f10d47c
-- title:
--   Per Det: per Fr conj
-- statement:
--   The Per Det construction uses the per Fr conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodRelabelMatrix.lean#L124-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodRelabelMatrix.lean#L124-L134

import Mathlib
import Definitions.hex_3f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtFJQOver
import Definitions.hex_9e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalCoordinateLatticeIsometryDetOne
import Definitions.hex_47.hex_a1.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RelabBijective
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_a9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRelabelMatrix
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.PerDet
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}

theorem GlobalTheory.ShFam.PerDet.perFr_conj {r : ℕ} (X : Data E r) (y : Frame X.Ψ r) (v : Fin r → E) (T : E →+* ℂ) (hT : T ∈ X.Ψ)
    (hT' : conjEmb T ∉ X.Ψ) (i : ℕ) (hi : X.p0 - 1 - i < r) :
    Formalism.L2.PjFree.perFr X y v (conjEmb T) i =
      hermC T X.Gm (col (mat y ⟨T, hT⟩) ⟨X.p0 - 1 - i, hi⟩) (Data.emb T v) := by sorry
