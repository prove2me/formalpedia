-- Prove2me | Theorems.hex_2b.hex_31.Thm_P2M_Formalism_IndefR_Eqv_Act_psiT_of_mem_GfC__d77a8b731d0d
-- name    : P2M_Formalism_IndefR_Eqv_Act_psiT_of_mem_GfC__d77a8b731d0d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:18:55.093648+00:00
-- url     : https://prove2.me/theorems/2b312909-6514-5b74-949d-b70f8262d561
-- title:
--   P2 M Formalism Indef R Eqv Act psi T of mem Gf C  d77a8b731d0d: P2 M Formalism Indef R Eqv Act psi T of mem Gf C  d77a8b731d0d
-- statement:
--   The P2 M Formalism Indef R Eqv Act psi T of mem Gf C  d77a8b731d0d construction uses the P2 M Formalism Indef R Eqv Act psi T of mem Gf C  d77a8b731d0d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/GEqBase.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/GEqBase.lean#L21-L29

import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_67.hex_a6.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.Act
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}

theorem P2M_Formalism_IndefR_Eqv_Act_psiT_of_mem_GfC__d77a8b731d0d {h : GA D V} (hh : h ∈ GfC V) (τ : D.what₂.Tau) : (matA D V h).map (psiT D τ) = 1 := by sorry

alias «Formalism».«IndefR».«Eqv».«Act».«psiT_of_mem_GfC'» := P2M_Formalism_IndefR_Eqv_Act_psiT_of_mem_GfC__d77a8b731d0d
