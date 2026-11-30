-- Prove2me | solution 1 for Nikodym.LowerBound.IsHomogeneousElem.smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:43:08.501476+00:00
-- url     : https://prove2.me/submissions/48dd83c6-4aac-4876-bc84-df699f368ba6

import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
variable {K : Type*} [Field K] {n : ℕ}
namespace Nikodym.LowerBound
namespace IsHomogeneousElem
theorem _root_.solution {J : Ideal (MvPolynomial (Fin n) K)}
    {r : MvPolynomial (Fin n) K ⧸ J} {e : ℕ} (a : K) (h : IsHomogeneousElem J r e) :
    IsHomogeneousElem J (a • r) e := by
  obtain ⟨G, hG, rfl⟩ := h
  exact ⟨a • G, by rw [MvPolynomial.smul_eq_C_mul]; exact hG.C_mul a, by
    rw [← Ideal.Quotient.mkₐ_eq_mk K, map_smul]⟩
end IsHomogeneousElem
end Nikodym.LowerBound
