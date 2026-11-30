-- Prove2me | Theorems.hex_2b.hex_9e.Thm_GlobalTheory_EZ_Ext_diagIso_hom_f
-- name    : GlobalTheory.EZ.Ext.diagIso_hom_f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:31:00.38348+00:00
-- url     : https://prove2.me/theorems/2b9e7980-ba37-584f-8258-047bdd2d77d9
-- title:
--   Ext: diag Iso hom f
-- statement:
--   The Ext construction uses the diag Iso hom f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPairPowerSumValue.lean#L263-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPairPowerSumValue.lean#L263-L272

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_ab.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPairPowerSumValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
universe u v
noncomputable section
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.Ext
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
variable (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
open GlobalTheory.EtC
variable (R : Type) [CommRing R]
set_option backward.isDefEq.respectTransparency false

theorem GlobalTheory.EZ.Ext.diagIso_hom_f (X : SimplicialObject Spc) (n : ℕ) :
    (diagIso R X).hom.f (-(n : ℤ)) = (chainsXIso R (bidiag.obj X) n).hom ≫
      ((diagCx ((freeBi R).obj X)).extendXIso ComplexShape.embeddingDownNat (fN n)).inv := by sorry
