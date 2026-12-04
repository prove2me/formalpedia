-- Prove2me | Theorems.hex_44.hex_03.Thm_GlobalTheory_ConjParahoric_exists_global
-- name    : GlobalTheory.ConjParahoric.exists_global
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:14:07.700611+00:00
-- url     : https://prove2.me/theorems/44035301-9795-5fc6-a5e2-6b3a74a89271
-- title:
--   Conj Parahoric: exists global
-- statement:
--   The Conj Parahoric construction uses the exists global property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsParahoricTypeVectorAtConjugatePlace.lean#L134-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsParahoricTypeVectorAtConjugatePlace.lean#L134-L153

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_67.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsParahoricTypeVectorAtConjugatePlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.ConjParahoric
open Filter Topology
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {p : HeightOneSpectrum (𝓞 F)} {q : HeightOneSpectrum (𝓞 E)}

theorem GlobalTheory.ConjParahoric.exists_global (N : ℕ) (d : (p.adicCompletion F)ˣ) : ∃ y : F, y ≠ 0 ∧
    Valued.v (algebraMap F (p.adicCompletion F) y * ((d⁻¹ : (p.adicCompletion F)ˣ) : p.adicCompletion F) - 1) <
      WithZero.exp (-(N : ℤ)) := by sorry
