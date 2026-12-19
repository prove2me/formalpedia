-- Prove2me | Theorems.hex_03.hex_4d.Thm_UpperTheory_V_Af_isSstAt_conj
-- name    : UpperTheory.V.Af.isSstAt_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:48:10.79986+00:00
-- url     : https://prove2.me/theorems/034d7922-eb12-549c-9722-69c1221a706a
-- title:
--   Af: is Sst At conj
-- statement:
--   The Af construction uses the is Sst At conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SstConj.lean#L35-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SstConj.lean#L35-L56

import Definitions.hex_08.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LevelIso
import Definitions.hex_54.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SatOfFixed
import Definitions.hex_ce.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_GlobFixed
import Definitions.hex_61.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FontaineParameterInvariantUnderConjugation
import Definitions.hex_9f.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SstConj
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.CoeffExt TensorProduct Module
open UpperTheory UpperTheory.V UpperTheory.V.Af

theorem UpperTheory.V.Af.isSstAt_conj {l : ℕ} [Fact l.Prime] (P : LocPrime l) {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
    {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] {Gw : Subgroup (Ω ≃ₐ[E] Ω)} (Bw : LocBridge l E Ω Gw O)
    {a : ℕ} {r r' : ↥Gw →* GL (Fin a) (Om l)} (A : GL (Fin a) (Om l)) (hc : ∀ g, r' g = A * r g * A⁻¹)
    (h : IsSstAt P Bw r) : IsSstAt P Bw r' := by sorry
