-- Prove2me | Theorems.hex_2f.hex_34.Thm_P2M_GlobalTheory_PBFc__Total_v_congr_8e0d4dd731c8
-- name    : P2M_GlobalTheory_PBFc__Total_v_congr_8e0d4dd731c8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T23:05:42.278894+00:00
-- url     : https://prove2.me/theorems/2f347c2f-148c-53fd-84d4-0fb7311257f2
-- title:
--   P2 M Global Theory PBFc  Total v congr 8e0d4dd731c8: P2 M Global Theory PBFc  Total v congr 8e0d4dd731c8
-- statement:
--   The P2 M Global Theory PBFc  Total v congr 8e0d4dd731c8 construction uses the P2 M Global Theory PBFc  Total v congr 8e0d4dd731c8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrossProductTwistedLeibnizRule.lean#L98-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrossProductTwistedLeibnizRule.lean#L98-L105

import Mathlib
import Definitions.hex_49.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossTZeroRight
import Definitions.hex_76.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAwChainsBijective
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Definitions.hex_a7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossProductTwistedLeibnizRule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec GlobalTheory.EZ GlobalTheory.PBFc
noncomputable section
open GlobalTheory GlobalTheory.PBFc
variable {R : Type} [CommRing R]

theorem P2M_GlobalTheory_PBFc__Total_v_congr_8e0d4dd731c8 {X : SimplicialObject Spc} {K : Cx R} {k : ℤ} (γ : Cochain (totChains R X) K k) (i₁ i₂ p p' t : ℤ)
    (hp : p = p') (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⟨i₁, i₂⟩ = p)
    (h' : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⟨i₁, i₂⟩ = p')
    (hv : p + k = t) (hv' : p' + k = t) :
    (biChains R X).ιTotal (ComplexShape.up ℤ) i₁ i₂ p h ≫ γ.v p t hv =
      (biChains R X).ιTotal (ComplexShape.up ℤ) i₁ i₂ p' h' ≫ γ.v p' t hv' := by sorry

alias «GlobalTheory».«PBFc».«ιTotal_v_congr» := P2M_GlobalTheory_PBFc__Total_v_congr_8e0d4dd731c8
