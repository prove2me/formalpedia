-- Prove2me | Theorems.hex_30.hex_29.Thm_Formalism_L2_Col_ctl_congr
-- name    : Formalism.L2.Col.ctl_congr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T05:45:52.937331+00:00
-- url     : https://prove2.me/theorems/302978ec-febf-525f-950d-1ea844fc47cc
-- title:
--   Col: ctl congr
-- statement:
--   The Col construction uses the ctl congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLaw.lean#L136-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLaw.lean#L136-L179

import Definitions.hex_51.hex_75.Def_Formalism_LocalToGlobal_Columns_LastRowColLevSym
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_77.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTopLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
open Classical

theorem Formalism.L2.Col.ctl_congr (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K)
    (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) {k₀ rS r t j n' N : ℕ} (hk : k₀ ≤ r) (hN1 : 1 ≤ N) (hn' : r + (j - 1) * t = n')
    (han : n' ≤ N - 1) (g : Sp E N →ₗ[E] Sp E N) (A : Sp E (N - 1) →ₗ[E] Sp E (N - 1)) (y : HomE E n' N) (κ : Sp E n' →ₗ[E] Sp E n')
    (hgA : ∀ p l, p < N - 1 → l < N - 1 → ∃ d, IntAt P d ∧
      Loc.atN (g (Loc.eN E N l)) p = Loc.atN (A (Loc.eN E (N - 1) l)) p + (q : E) * d)
    (hgl : ∀ p, p < N - 1 → ∃ d, IntAt P d ∧ Loc.atN (g (Loc.eN E N (N - 1))) p = (q : E) * d)
    (hY : ∀ l s, l < N → s < n' → IntAt P (Loc.atN (y (κ (Loc.eN E n' s))) l)) :
    LocE.PhiGS (P := P) q ψ₀ χ k₀ rS r t j 0 n' 0 (N - 1) (prXpG E N ∘ₗ (g ∘ₗ y ∘ₗ κ) ∘ₗ LinearMap.funLeft E E (Fin.castAdd 0)) =
      LocE.PhiGS (P := P) q ψ₀ χ k₀ rS r t j 0 n' 0 (N - 1) (A ∘ₗ (prXpG E N ∘ₗ y ∘ₗ LinearMap.funLeft E E (Fin.castAdd 0)) ∘ₗ κ) := by sorry
