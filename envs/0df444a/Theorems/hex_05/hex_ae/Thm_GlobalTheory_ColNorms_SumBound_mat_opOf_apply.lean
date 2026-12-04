-- Prove2me | Theorems.hex_05.hex_ae.Thm_GlobalTheory_ColNorms_SumBound_mat_opOf_apply
-- name    : GlobalTheory.ColNorms.SumBound.mat_opOf_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:11:21.461741+00:00
-- url     : https://prove2.me/theorems/05ae609a-40f2-5a05-9f83-4892722bc02a
-- title:
--   Sum Bound: mat op Of apply
-- statement:
--   The Sum Bound construction uses the mat op Of apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SqNormClassSumMatrixLeCauchySchwarz.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SqNormClassSumMatrixLeCauchySchwarz.lean#L14-L20

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_7a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAtInvNatSmulSelf
import Definitions.hex_69.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SqNormClassSumMatrixLeCauchySchwarz
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.SumBound
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem GlobalTheory.ColNorms.SumBound.mat_opOf_apply {F F' : GFam K} (M : GFam.Mat F F') (hF : F.Ok) (s : ∀ b, (F.mem b).Sec) (φ : F.Forms) (b' : F'.β)
    (d' : F'.D b') :
    ((M.opOf hF s φ b' : (F'.mem b').EqFun) : F'.D b' → F'.V) d' =
      ∑ b, (M b b').appOf (hF b) (s b) (φ b : (F.mem b).D → F.V) d' := by sorry
