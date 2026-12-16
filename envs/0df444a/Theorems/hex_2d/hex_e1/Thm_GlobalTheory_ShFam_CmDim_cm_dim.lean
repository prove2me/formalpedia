-- Prove2me | Theorems.hex_2d.hex_e1.Thm_GlobalTheory_ShFam_CmDim_cm_dim
-- name    : GlobalTheory.ShFam.CmDim.cm_dim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:09:14.998478+00:00
-- url     : https://prove2.me/theorems/2de17b1d-04e4-50c4-bfeb-e4338806944b
-- title:
--   Cm Dim: cm dim
-- statement:
--   The Cm Dim construction uses the cm dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwoMulCardPsi.lean#L52-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwoMulCardPsi.lean#L52-L62

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_ba.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostRank
import Definitions.hex_ff.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulCardPsi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.TrueGeo GlobalTheory.ShFam
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.CmDim

theorem GlobalTheory.ShFam.CmDim.cm_dim : ∀ (D : D7) (A : Amb D), Nonempty (CmList A) ∧ 2 < Module.finrank ℚ D.host.E / 2 ∧
    ∀ (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (i : s.Comp),
      (Φ.C i).Y.dim = Formalism.DegreeFormula.dimFl D.what₂.Tau N := by sorry
