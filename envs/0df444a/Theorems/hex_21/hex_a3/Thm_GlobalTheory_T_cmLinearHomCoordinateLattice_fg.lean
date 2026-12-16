-- Prove2me | Theorems.hex_21.hex_a3.Thm_GlobalTheory_T_cmLinearHomCoordinateLattice_fg
-- name    : GlobalTheory.T.cmLinearHomCoordinateLattice_fg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:35:23.117842+00:00
-- url     : https://prove2.me/theorems/21a3caf3-dc29-5b42-8754-1972ed20d4ac
-- title:
--   T: cm Linear Hom Coordinate Lattice fg
-- statement:
--   The T construction uses the cm Linear Hom Coordinate Lattice fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmLinearHomCoordinateLatticeFgStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmLinearHomCoordinateLatticeFgStatement.lean#L7-L11

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLinearHomCoordinateLatticeFg
import Mathlib
import Definitions.hex_46.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLinearHomProd
import Definitions.hex_19.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLinearHomCoordinateLatticeFgStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cmLinearHomCoordinateLattice_fg : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E),
    GlobalTheory.IndefiniteRowSideFullHecke.EigenvectorLieDegree.IsHostField H → ∀ (K : Type) [Field K] [NumberField K] (ρ : 𝓞 K) (σ₁ : K →+* ℂ) (p : ℕ)
    (X : GlobalTheory.CM.CMObj H K ρ σ₁ p 0),
    (GlobalTheory.FlatCM.HomLat.lat X).FG := by sorry
