-- Prove2me | Theorems.hex_3c.hex_fe.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_length_elementary_diag_elementary
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.length_elementary_diag_elementary
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:46:25.893518+00:00
-- url     : https://prove2.me/theorems/3cfeea98-38eb-56a9-bd1d-e37262682ccb
-- title:
--   Local Lattice Bases: length elementary diag elementary
-- statement:
--   The Local Lattice Bases construction uses the length elementary diag elementary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/LocalBasisChangeDecompCompatible.lean#L158-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/LocalBasisChangeDecompCompatible.lean#L158-L221

import Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
import Definitions.hex_44.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwDecomp
import Definitions.hex_62.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationDetBasisChange
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_ec.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LinearIndependentProdRenameOfCard
import Definitions.hex_db.hex_37.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LocalBasisChangeDecompCompatible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open MvPolynomial
variable (O : Subring ℂ) {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ)
variable {O}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.length_elementary_diag_elementary (K₁ K₂ K₁' K₂' Dm Dp : Matrix (Fin r) (Fin r) ℂ) (h₁ : K₁ ∈ bwA_EO O r) (h₂ : K₂ ∈ bwA_EO O r)
    (h₁' : K₁' ∈ bwA_EO O r) (h₂' : K₂' ∈ bwA_EO O r) (e12 : K₁' * K₁ = 1) (e21 : K₂ * K₂' = 1) (e22 : K₂' * K₂ = 1)
    (hDD : Dm * Dp = 1) (hDD' : Dp * Dm = 1) (c : ℂ) (hc : c ≠ 0) (η : Oˣ) :
    Module.length O (((bwA_span O hn ν).map (mvPolynomialRowLinearMap O (K₁ * Dm * K₂))).map (mvPolynomialScalingMap O c) ⧸
        ((bwA_span O hn ν).map (mvPolynomialScalingMap O (c * ((η : O) : ℂ)))).comap
          (((bwA_span O hn ν).map (mvPolynomialRowLinearMap O (K₁ * Dm * K₂))).map (mvPolynomialScalingMap O c)).subtype) =
      Module.length O (bwA_span O hn ν ⧸ ((bwA_span O hn ν).map (mvPolynomialRowLinearMap O Dp)).comap (bwA_span O hn ν).subtype) := by sorry
