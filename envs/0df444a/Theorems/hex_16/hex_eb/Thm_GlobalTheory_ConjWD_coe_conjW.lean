-- Prove2me | Theorems.hex_16.hex_eb.Thm_GlobalTheory_ConjWD_coe_conjW
-- name    : GlobalTheory.ConjWD.coe_conjW
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:14:09.947169+00:00
-- url     : https://prove2.me/theorems/16eb1dac-efbc-54b7-8f88-80879111bde5
-- title:
--   Conj WD: coe conj W
-- statement:
--   The Conj WD construction uses the coe conj W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilDeligneRelUnique.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilDeligneRelUnique.lean#L34-L35

import Mathlib
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_89.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAevalEqSmulOnEigenspace
import Definitions.hex_16.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecompositionElementFrobeniusPowerStatement
import Definitions.hex_c4.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaLiftOfResidualTrivialStatement
import Definitions.hex_d3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneRelUnique
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix MeasureTheory TensorProduct Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.ConjWD
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem GlobalTheory.ConjWD.coe_conjW (g : G E Ω) (hg : g ∈ Dec (F := E) A) (σ : Weil h) :
    (conjW g hg σ : G E Ω) = g * σ * g⁻¹ := by sorry

attribute [defeq] GlobalTheory.ConjWD.coe_conjW
