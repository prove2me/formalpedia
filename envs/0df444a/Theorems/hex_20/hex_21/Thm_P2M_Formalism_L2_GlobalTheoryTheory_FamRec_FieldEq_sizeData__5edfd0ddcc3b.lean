-- Prove2me | Theorems.hex_20.hex_21.Thm_P2M_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_sizeData__5edfd0ddcc3b
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_sizeData__5edfd0ddcc3b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:57:25.137249+00:00
-- url     : https://prove2.me/theorems/202132e5-f8e2-5b7c-a7c4-94f8b2750e64
-- title:
--   P2 M Formalism L2 Global Theory Theory Fam Rec Field Eq size Data  5edfd0ddcc3b: P2 M Formalism L2 Global Theory Theory Fam Rec Field Eq size Data  5edfd0ddcc3b
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Fam Rec Field Eq size Data  5edfd0ddcc3b construction uses the P2 M Formalism L2 Global Theory Theory Fam Rec Field Eq size Data  5edfd0ddcc3b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L1234-L1237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L1234-L1237

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
open Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LHost
open Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq
variable {U0 : Type} [Fintype U0] {W : U0 → Type} [∀ u0, Fintype (W u0)] [∀ u0, Nonempty (W u0)] {Top Top' : Type}
  [Fintype Top] [Fintype Top'] {m f f' : ℕ} {A : Data U0 W Top m f} {B : Data U0 W Top' m f'} {eT : Top ≃ Top'}
  {eF : Fin f ≃ Fin f'}
variable (h : FieldEq A B eT eF)
include h

theorem P2M_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_sizeData__5edfd0ddcc3b (C : Consts) (Xpp : ℝ) (hA : LChain.SizeData₂ A C Xpp) : LChain.SizeData₂ B C Xpp := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«FamRec».«FieldEq».«sizeData₂» := P2M_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_sizeData__5edfd0ddcc3b
