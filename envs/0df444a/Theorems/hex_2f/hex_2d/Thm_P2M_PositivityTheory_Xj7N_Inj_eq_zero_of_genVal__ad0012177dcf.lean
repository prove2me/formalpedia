-- Prove2me | Theorems.hex_2f.hex_2d.Thm_P2M_PositivityTheory_Xj7N_Inj_eq_zero_of_genVal__ad0012177dcf
-- name    : P2M_PositivityTheory_Xj7N_Inj_eq_zero_of_genVal__ad0012177dcf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:55:56.960999+00:00
-- url     : https://prove2.me/theorems/2f2dd849-c61c-543f-9318-bdcd29b8f269
-- title:
--   P2 M Positivity Theory Xj7 N Inj eq zero of gen Val  ad0012177dcf: P2 M Positivity Theory Xj7 N Inj eq zero of gen Val  ad0012177dcf
-- statement:
--   The P2 M Positivity Theory Xj7 N Inj eq zero of gen Val  ad0012177dcf construction uses the P2 M Positivity Theory Xj7 N Inj eq zero of gen Val  ad0012177dcf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/NefModelVolumes/InjectivityWeightSectionsOf.lean#L79-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/NefModelVolumes/InjectivityWeightSectionsOf.lean#L79-L85

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ac.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsModelOf
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRatSecOfPull
import Definitions.hex_11.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsChowFormIntLineZero
import Definitions.hex_8b.hex_18.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_WeightSectionsHeightEstimate
import Definitions.hex_3e.hex_bf.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_WeightSectionsCdvrEstimate
import Definitions.hex_c8.hex_2b.Def_Development_WeilBound_CoreStatements_NefModelVolumes_InjectivityWeightSectionsOf
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open PositivityTheory PositivityTheory.Xj7N PositivityTheory.Xj7N.Inj
open GlobalTheory

theorem P2M_PositivityTheory_Xj7N_Inj_eq_zero_of_genVal__ad0012177dcf {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r}
    {Z : Comp Xo c} {G : WTZ E} {f : Rul Xo c} (hf : f ∈ cuspOn U Z G) (h0 : genVal Z f = 0) : f = 0 := by sorry

alias «PositivityTheory».«Xj7N».«Inj».«eq_zero_of_genVal'» := P2M_PositivityTheory_Xj7N_Inj_eq_zero_of_genVal__ad0012177dcf
