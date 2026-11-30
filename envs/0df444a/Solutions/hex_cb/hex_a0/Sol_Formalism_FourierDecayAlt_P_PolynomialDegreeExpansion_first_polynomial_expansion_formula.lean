-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PolynomialDegreeExpansion.first_polynomial_expansion_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:38:57.269144+00:00
-- url     : https://prove2.me/submissions/7751577a-08a5-4ab0-9a2c-0c390919470e

import Definitions.hex_86.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeActionExpansion
import Definitions.hex_7c.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordMonicExtraction
import Definitions.hex_14.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialDegreeExpansion
import Theorems.hex_16.hex_5a.Thm_Formalism_FourierDecayAlt_P_FreeActionExpansion_expand


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PolynomialDegreeExpansion
open Finset Polynomial Formalism.FourierDecayAlt.FormPairingAction Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P.GramProductIdentities Formalism.FourierDecayAlt.P.RealWeightedForms
open scoped Matrix
namespace Formalism.FourierDecayAlt.P.PolynomialDegreeExpansion
theorem _root_.solution : PositionExpansionTopCoefficients := by
  intro A S V _ _ _ _ _ _ _ _ _ _ ρ QQ q f fi s w n vA vB vAv vBv K sl x Ξ y hData hΞ
  obtain ⟨-, -, -, -, hinj, hnew, -, -, -, -, hx⟩ := hData
  have h := Formalism.FourierDecayAlt.P.FreeActionExpansion.expand ρ QQ f s w vA vB vAv vBv x Ξ hΞ hx (Lp sl y) ?_ ?_ ?_ 1 1
  · simp only [one_smul] at h
    unfold WK
    rw [h]
    congr 1
    simp [Lp, List.map_ofFn, Function.comp_def]
  · intro l hl
    simp only [Lp, List.mem_ofFn] at hl
    obtain ⟨a, rfl⟩ := hl
    simp
  · simp only [Lp, List.map_ofFn]
    exact List.nodup_ofFn.mpr hinj
  · intro l hl
    simp only [Lp, List.mem_ofFn] at hl
    obtain ⟨a, rfl⟩ := hl
    exact hnew a
end Formalism.FourierDecayAlt.P.PolynomialDegreeExpansion
