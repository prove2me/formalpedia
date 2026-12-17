-- Prove2me | Theorems.hex_3f.hex_df.Thm_GlobalTheory_FlagCell2_BaseVol_prod_mem
-- name    : GlobalTheory.FlagCell2.BaseVol.prod_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:53:38.968591+00:00
-- url     : https://prove2.me/theorems/3fdf9ae2-eb73-5eb6-b90d-9c578a1a1bf3
-- title:
--   Base Vol: prod mem
-- statement:
--   The Base Vol construction uses the prod mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopDegreeDensityBaseFormMulFibreVolume.lean#L34-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopDegreeDensityBaseFormMulFibreVolume.lean#L34-L47

import Mathlib
import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BsLApply
import Definitions.hex_11.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensMulPullHeadL
import Definitions.hex_78.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDensityBaseFormMulFibreVolume
import Theorems.hex_87.hex_dd.Thm_GlobalTheory_FlagFibre_IsBlockSL2Embedding_card
import Theorems.hex_0b.hex_96.Thm_GlobalTheory_LocFub_TopDens_dens_add
import Theorems.hex_c0.hex_f9.Thm_GlobalTheory_LocFub_TopDens_dens_smul
import Theorems.hex_1b.hex_9c.Thm_GlobalTheory_LocFub_TopDens_dens_zero
import Theorems.hex_06.hex_c0.Thm_GlobalTheory_PrincipalIntegral_sym
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc GlobalTheory.FlagCell2
open GlobalTheory.FlagFibre (Low)
open scoped Matrix ContDiff ComplexOrder ENNReal Classical
set_option autoImplicit false
open GlobalTheory GlobalTheory.FlagCell2 GlobalTheory.FlagCell2.BaseVol
open GlobalTheory.LocFub.TopDens (dens_smul dens_add dens_zero)
variable {n d : ℕ} {J : Type}

theorem GlobalTheory.FlagCell2.BaseVol.prod_mem (g : J → Fin n) (s : Finset J) :
    ((∏ j ∈ s, (Complex.I / 2) • sym (g j, g j) : Ev n) : Alt n) ∈ ⋀[ℂ]^(2 * s.card) (Fin n ⊕ Fin n → ℂ) := by sorry
