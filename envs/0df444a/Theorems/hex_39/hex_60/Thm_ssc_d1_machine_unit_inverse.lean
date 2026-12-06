-- Prove2me | Theorems.hex_39.hex_60.Thm_ssc_d1_machine_unit_inverse
-- name    : ssc_d1_machine_unit_inverse
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:05:04.272216+00:00
-- url     : https://prove2.me/theorems/396033ee-051c-5c5e-ac6c-3f0e657009a2
-- title:
--   Computing a unit inverse in packed coordinates
-- statement:
--   The concrete polynomial-time program agrees on every unit with the reference inverse search used for interpolation, for all extension degrees and all positive precisions.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_9e.hex_d4.Def_SscCoefficientMachine
import Definitions.hex_64.hex_49.Def_SscInverseProgram

open Ssc Ssc.D1 Ssc.D1.WordRing
attribute [local irreducible] Ssc.D1.InverseProgram.inverse

theorem ssc_d1_machine_unit_inverse (p d : ℕ) (f : Polynomial (Scalars p)) (mon : f.Monic)
    (degree : f.natDegree=d+1) (irr : Irreducible (f.map (reduction p)))
    (low x : Vector (Scalars p) (d+1)) (coeff : ∀ i : Fin (d+1),low.get i=f.coeff i.val)
    (unit : IsUnit (RingCode.evaluate (AdjoinRoot.of f) (AdjoinRoot.root f) x)) :
    let K := CoefficientMachine.quotient WordRing.residues
    let params := CoefficientMachine.base (p+1) d low
    let enc := Pointwise.words (TapeCodec.residue (p+1)).write
    let one := RingCode.scalarOne (p:=p+1) (d:=d)
    ∃ y, RingCode.inverse low x=some y ∧ ∀ s : WordCode.Store (75+32),
      Agrees K.settings (s ∘ CoefficientProgram.internal 75) params →
      s (WordPlan.publicPort 75 0)=enc one → s (WordPlan.publicPort 75 1)=enc x →
      (s (WordPlan.publicPort 75 6)).length=p+1 → (s (WordPlan.publicPort 75 7)).length=d →
      (InverseProgram.inverse K).proc.result s (WordPlan.publicPort 75 2)=enc y := by sorry
