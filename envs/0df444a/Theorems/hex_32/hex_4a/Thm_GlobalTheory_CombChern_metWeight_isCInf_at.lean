-- Prove2me | Theorems.hex_32.hex_4a.Thm_GlobalTheory_CombChern_metWeight_isCInf_at
-- name    : GlobalTheory.CombChern.metWeight_isCInf_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:24:49.452367+00:00
-- url     : https://prove2.me/theorems/324a2a84-54a3-5a3a-8004-5d5b6f62cee8
-- title:
--   Comb Chern: met Weight is CInf at
-- statement:
--   The Comb Chern construction uses the met Weight is CInf at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralOfCombinedMetrics.lean#L99-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralOfCombinedMetrics.lean#L99-L130

import Mathlib
import Definitions.hex_ab.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgAtlasAtlasOf
import Definitions.hex_53.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MSmoothOfWeightIffIsCInf
import Definitions.hex_32.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassPotential
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_d4.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetWeightIsCInfOfPotential
import Definitions.hex_a2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfMetWeightEqPotentialHolo
import Definitions.hex_52.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereIntegralInvariantHomeomorphTransport
import Definitions.hex_7c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPotentialTransportHomeomorph
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictChernPart
import Definitions.hex_ef.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralOfCombinedMetrics
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CxPts GlobalTheory.Mean4O.CombForm
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CombChern
variable {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F}

theorem GlobalTheory.CombChern.metWeight_isCInf_at {e : ℕ} {M : Man e} (I : ManIs M Y) (a : Fin (M.n + 1)) {Δ : Y.Dv}
    {m : C.Met Y (I.ε a) Δ} (hm : ∀ y, PosAt m y) {Q : LocPot (M.X a)}
    (hQ : IsPot (I.pt a) m Q ∧ IsPotential (M.A a) Q) : (metWeight Δ m hm).IsCInf := by sorry
