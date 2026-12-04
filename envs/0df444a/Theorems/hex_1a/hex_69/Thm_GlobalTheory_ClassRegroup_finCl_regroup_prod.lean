-- Prove2me | Theorems.hex_1a.hex_69.Thm_GlobalTheory_ClassRegroup_finCl_regroup_prod
-- name    : GlobalTheory.ClassRegroup.finCl_regroup_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:14:36.104782+00:00
-- url     : https://prove2.me/theorems/1a69f80b-d748-52b6-b123-b0439ebe19f0
-- title:
--   Class Regroup: fin Cl regroup prod
-- statement:
--   The Class Regroup construction uses the fin Cl regroup prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralEqVolMulSum.lean#L316-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralEqVolMulSum.lean#L316-L358

import Mathlib
import Definitions.hex_58.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassSumIntegral
import Definitions.hex_97.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GamOrdNeZero
import Definitions.hex_ff.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPart
import Definitions.hex_81.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqVolMulSum
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory Formalism.L2.Theta
open Formalism.IndefR
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ClassRegroup
open GlobalTheory.FunObj
variable {D : D7}

theorem GlobalTheory.ClassRegroup.finCl_regroup_prod {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (V : ι → HSp D) (V' : κ → HSp D)
    (hV : ∀ v, ∀ φ : D.host.E →+* ℂ, ((V v).gram.map φ).PosDef) (hV' : ∀ v, ∀ φ : D.host.E →+* ℂ, ((V' v).gram.map φ).PosDef)
    {K K'' : ∀ v, Subgroup (GL (Fin (V v).rank) (Lev.EAf D))} {L L'' : ∀ v, Subgroup (GL (Fin (V' v).rank) (Lev.EAf D))}
    (hK : ∀ v, IsCO (V v) (K v)) (hK'' : ∀ v, IsCO (V v) (K'' v)) (hle : ∀ v, K'' v ≤ K v)
    (hL : ∀ v, IsCO (V' v) (L v)) (hL'' : ∀ v, IsCO (V' v) (L'' v)) (hle' : ∀ v, L'' v ≤ L v)
    {μ : ∀ v, Measure (GA D (V v))} {𝓕 : ∀ v, Set (GA D (V v))} (hμ : ∀ v, Links.IsMeasDef (V v) (K v) (μ v) (𝓕 v))
    {μ' : ∀ v, Measure (GA D (V' v))} {𝓕' : ∀ v, Set (GA D (V' v))} (hμ' : ∀ v, Links.IsMeasDef (V' v) (L v) (μ' v) (𝓕' v))
    (f : (∀ v, GfC (V v)) → (∀ v, GfC (V' v)) → ℂ) (hf : ∀ y, IsInvAt V K fun x => f x y) (hf' : ∀ x, IsInvAt V' L (f x)) :
    ∑ᶠ c : (∀ v, FinCl (V v) (K'' v)) × (∀ v, FinCl (V' v) (L'' v)),
        ((∏ v, ((μ v ((K'' v).comap (Lev.finE (V v)))).toReal : ℂ) * ((gamOrd (V v) (K'' v) (Quotient.out (c.1 v)) : ℂ))⁻¹) *
          ∏ v, ((μ' v ((L'' v).comap (Lev.finE (V' v)))).toReal : ℂ) * ((gamOrd (V' v) (L'' v) (Quotient.out (c.2 v)) : ℂ))⁻¹) *
          f (fun v => Quotient.out (c.1 v)) (fun v => Quotient.out (c.2 v)) =
      ∑ᶠ c : (∀ v, FinCl (V v) (K v)) × (∀ v, FinCl (V' v) (L v)),
        ((∏ v, ((gamOrd (V v) (K v) (Quotient.out (c.1 v)) : ℂ))⁻¹) * ∏ v, ((gamOrd (V' v) (L v) (Quotient.out (c.2 v)) : ℂ))⁻¹) *
          f (fun v => Quotient.out (c.1 v)) (fun v => Quotient.out (c.2 v)) := by sorry
