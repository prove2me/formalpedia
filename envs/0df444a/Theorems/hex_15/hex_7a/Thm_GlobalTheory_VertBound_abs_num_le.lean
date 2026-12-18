-- Prove2me | Theorems.hex_15.hex_7a.Thm_GlobalTheory_VertBound_abs_num_le
-- name    : GlobalTheory.VertBound.abs_num_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:18:23.636038+00:00
-- url     : https://prove2.me/theorems/157a2841-f472-5d1b-9d0b-a80d4076c95c
-- title:
--   Vert Bound: abs num le
-- statement:
--   The Vert Bound construction uses the abs num le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormLogBoundPrimeWeights.lean#L21-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormLogBoundPrimeWeights.lean#L21-L117

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_af.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightBoundedByPrimeWeightsStatement
import Definitions.hex_96.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeDivisorsEffectiveFiniteDisjointStatement
import Definitions.hex_58.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralSubschemePrimeFibreStatement
import Definitions.hex_6c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefIntersectionNumberNonnegSubschemeStatement
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightOfRationalSectionViaDivisorStatement
import Definitions.hex_a2.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeDivisorIntegralSubschemeDimensionStatement
import Definitions.hex_38.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLogBoundPrimeWeights
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_d5.hex_4a.Thm_GlobalTheory_FormalLog_CZ_cons
import Theorems.hex_e6.hex_00.Thm_GlobalTheory_ZJ_Core_Test_cl
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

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
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
open GlobalTheory.Cartier
noncomputable section
open GlobalTheory GlobalTheory.VertBound

theorem GlobalTheory.VertBound.abs_num_le : Hypotheses2 → ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (D : ℕ), Y.dim = D → ∀ num : Form (Cl V.p) D, IsArForm D num → ∀ (M : HermLB V.p) (lg : ∀ v : HeightOneSpectrum (𝓞 F), TrueGeo.Ext v → AlgPt Y → ℝ), Norms V M (fun _ => 1) (fun _ _ => 0) lg → ∀ (S : Finset ℕ) (a : ℕ → ℝ), (∀ l ∈ S, l.Prime ∧ 0 ≤ a l) → (∀ (v : HeightOneSpectrum (𝓞 F)) (e : TrueGeo.Ext v) (y : AlgPt Y), |lg v e y| ≤ (if resP v ∈ S then a (resP v) else 0) * (-Real.log (e.w (resP v : AlgebraicClosure F)))) → ∀ N : Fin D → HermLB V.p, (∀ j, ∀ l ∈ S, NefOver (N j) l) → |num (Fin.cons (cl M) fun j => cl (N j))| ≤ (∑ l ∈ S, a l * Real.log l) * num (Fin.cons (cl (oneB V.p)) fun j => cl (N j)) := by sorry
