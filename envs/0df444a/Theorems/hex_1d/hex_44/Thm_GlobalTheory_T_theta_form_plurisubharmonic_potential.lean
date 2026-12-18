-- Prove2me | Theorems.hex_1d.hex_44.Thm_GlobalTheory_T_theta_form_plurisubharmonic_potential
-- name    : GlobalTheory.T.theta_form_plurisubharmonic_potential
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:53:34.267501+00:00
-- url     : https://prove2.me/theorems/1d4429f5-4395-51d1-9cd9-cce9c1f808c0
-- title:
--   T: theta form plurisubharmonic potential
-- statement:
--   The T construction uses the theta form plurisubharmonic potential property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFormPlurisubharmonicPotentialStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFormPlurisubharmonicPotentialStatement.lean#L14-L15

import Mathlib
import Definitions.hex_39.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFormPlurisubharmonicPotential
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_f4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFormPlurisubharmonicPotentialStatement
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open AlgebraicGeometry CategoryTheory MeasureTheory Set GlobalTheory.ShFam GlobalTheory.ChernReg GlobalTheory.CxPts GlobalTheory.TrueGeo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ProjVar Formalism.L2.Pj Formalism.L2.Geo GlobalTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.theta_form_plurisubharmonic_potential : Hypotheses2 → HypothesesH → OnCore fun D O x _ => ∀ c (σ : D.what₂.LL →+* ℂ) τ (i : Fin O.N), (i : ℕ) + 1 < O.N → ∃ v : Pts (O.var c) σ → EReal, GlobalTheory.Published.IsFormPsh (AnRead.all (O.var c).str σ (O.var c).dim) (thW (refMet x O.Φ) c σ (fund τ i)) v ∧ ∀ y ∈ offBd O.Φ c σ, (v y).toReal = psi O x c σ τ i y := by sorry
