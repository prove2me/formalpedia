-- Prove2me | Theorems.hex_0c.hex_7f.Thm_GlobalTheory_BoxPowerProbe_c_compatible
-- name    : GlobalTheory.BoxPowerProbe.c_compatible
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:09:21.169904+00:00
-- url     : https://prove2.me/theorems/0c7f7dff-9e39-533d-80c9-bfbcb93a3e37
-- title:
--   Box Power Probe: c compatible
-- statement:
--   The Box Power Probe construction uses the c compatible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/ConclusionNotEmpty.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/ConclusionNotEmpty.lean#L37-L41

import Mathlib
import Definitions.hex_f6.hex_82.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GPowPf
import Definitions.hex_7b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerRosatiTauBalAction
import Definitions.hex_2a.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PremisesMetRankOne
import Definitions.hex_5c.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_InhTate
import Definitions.hex_e6.hex_eb.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ConclusionNotEmpty
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Out.InhTate
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BoxPowerProbe
variable {R : Type} [CommRing R] [IsDomain R]

theorem GlobalTheory.BoxPowerProbe.c_compatible {D' D : DegPre R} {n : ℕ} (pD : IsPowDeg D' D n) (f : D.P.A ⟶ D.P.A) (f' : D'.P.A ⟶ D'.P.A)
    (a : D.X → D.X) (ef : ∀ i, f' ≫ pD.pw.pr i = pD.pw.pr i ≫ f) (ca : ∀ y, D.c (a y) = D.c y ≫ f) (x : D'.X) :
    D'.c (pD.xe.symm fun i => a (pD.xe x i)) = D'.c x ≫ f' := by sorry
