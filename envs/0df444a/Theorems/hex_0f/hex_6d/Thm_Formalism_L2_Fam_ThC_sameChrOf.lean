-- Prove2me | Theorems.hex_0f.hex_6d.Thm_Formalism_L2_Fam_ThC_sameChrOf
-- name    : Formalism.L2.Fam.ThC.sameChrOf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:14:42.442499+00:00
-- url     : https://prove2.me/theorems/0f6d2b13-a7a2-5bf0-a0bf-da07e5d5b069
-- title:
--   Th C: same Chr Of
-- statement:
--   The Th C construction uses the same Chr Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCX.lean#L367-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCX.lean#L367-L397

import Definitions.hex_63.hex_eb.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaC
import Definitions.hex_b0.hex_65.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCI
import Definitions.hex_52.hex_e7.Def_Formalism_LocalToGlobal_JointCharacters_TauEEqEmbTau
import Definitions.hex_ef.hex_a8.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.Host Formalism.L2.JoinChr Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
variable {D : D7}
variable {C : CharFrame D} {nch : NChoice D} (Tp : TupTied D C nch)
variable (B : AdBC D)
variable {ψ : AddChar (AF D.host.F) ℂ} (Gc : ChrGaps B) (G : FormGaps D) (P : PerGaps ψ) (hE : ExpU D) (Om : WeilC ψ)
  (f : Free Om)

theorem Formalism.L2.Fam.ThC.sameChrOf (hS : SpSig D) (hW : WittLow D) :
    SameChr (thetaCompatibilityOf G P hE Om (chrInOf Tp B Gc) f hS hW) (thetaChrOf Tp B Gc G P hE Om f) := by sorry
