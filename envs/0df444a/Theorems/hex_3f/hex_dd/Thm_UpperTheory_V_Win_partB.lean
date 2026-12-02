-- Prove2me | Theorems.hex_3f.hex_dd.Thm_UpperTheory_V_Win_partB
-- name    : UpperTheory.V.Win.partB
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:19:58.432184+00:00
-- url     : https://prove2.me/theorems/3fddac03-367f-584f-8d74-49b34fa235a4
-- title:
--   Win: part B
-- statement:
--   The Win construction uses the part B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LayeredIsomorphisms/PartB.lean#L50-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LayeredIsomorphisms/PartB.lean#L50-L95

import Mathlib
import Definitions.hex_46.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_SecondBound
import Definitions.hex_6b.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_AbelianFieldHasMuIffExistsPrimitiveRoot
import Definitions.hex_8e.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ShaLenEqShaInv
import Definitions.hex_aa.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Exc
import Definitions.hex_2f.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Layerex
import Definitions.hex_92.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_EquivOfRange
import Definitions.hex_a8.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Layeriso
import Definitions.hex_d5.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Point2
import Definitions.hex_59.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Vvat
import Definitions.hex_e3.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Final
import Definitions.hex_90.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_PartB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.GaloisCohomology UpperTheory.Top UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Win

theorem UpperTheory.V.Win.partB :
    ∀ CK : ℝ, 0 < CK → LemmaK CK → ∀ (l R : ℕ) [Fact l.Prime], l ≠ 2 → ∀ A : AbF, A.HasMu l →
      ∀ (L₀ : Type) [Field L₀] [NumberField L₀], IsAbField A L₀ → ABound l R L₀ →
        ∀ J Ct eps A1 : ℝ, 0 < J → 0 ≤ Ct → 0 < eps → ∃ x0 : ℝ, ∀ e t : ℝ → ℕ, admitted A1 Ct e t → ∀ X : ℝ,
          ∃ Exc : Finset ℕ, Exc.card ≤ R ∧ ∀ x ≥ x0, X ^ (1 / J) ≤ x → x ≤ X → Good (eps / (2 * CK)) Ct Exc x →
            ∀ (L₀' : Type) [Field L₀'] [NumberField L₀'], IsAbField A L₀' →
              ∀ (L₁ : Type) [Field L₁] [NumberField L₁] [Algebra L₀' L₁], IsLayer l (jZero l R) L₀' L₁ →
                VVat l L₁ (t x) (Real.exp (x ^ (4 * eps / 5))) := by sorry
