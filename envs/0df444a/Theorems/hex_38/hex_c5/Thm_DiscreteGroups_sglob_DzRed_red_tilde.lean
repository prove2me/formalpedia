-- Prove2me | Theorems.hex_38.hex_c5.Thm_DiscreteGroups_sglob_DzRed_red_tilde
-- name    : DiscreteGroups.sglob.DzRed.red_tilde
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:05:20.00061+00:00
-- url     : https://prove2.me/theorems/38c5d36a-c0fd-5538-9bf2-30eb5a59c7f8
-- title:
--   Dz Red: red tilde
-- statement:
--   The Dz Red construction uses the red tilde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/PhiTilde.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/PhiTilde.lean#L27-L28

import Mathlib
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_91.hex_d0.Def_Development_DiscreteGroups_GlobalIrreducibility_FLRight
import Definitions.hex_16.hex_11.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedInt
import Definitions.hex_37.hex_e9.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepI
import Definitions.hex_02.hex_8d.Def_Development_DiscreteGroups_GlobalIrreducibility_PhiTilde
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
  GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Whittaker
open scoped Pointwise
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {g : ℕ} [Fact g.Prime]
  (i : ℚ_[g] ≃+* w.adicCompletion E)

theorem DiscreteGroups.sglob.DzRed.red_tilde {n : ℕ} (κ : GL (Fin n) ℤ_[g]) : GlobalTheory.GLp.red g n (tilde κ) = tilde (GlobalTheory.GLp.red g n κ) := by sorry
