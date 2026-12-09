-- Prove2me | Theorems.hex_11.hex_fa.Thm_Formalism_L2_Col_ctl_tgt
-- name    : Formalism.L2.Col.ctl_tgt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T05:47:24.444366+00:00
-- url     : https://prove2.me/theorems/11fa37af-0ffd-5a18-82d5-1a1020181f25
-- title:
--   Col: ctl tgt
-- statement:
--   The Col construction uses the ctl tgt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLaw.lean#L457-L514
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLaw.lean#L457-L514

import Definitions.hex_51.hex_75.Def_Formalism_LocalToGlobal_Columns_LastRowColLevSym
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_77.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTopLaw
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.ctl_tgt (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) {N' k₀ r t m rS : ℕ}
    (hN' : N' = r + m * t) (hrN : r ≤ N' + 1) (hr' : r ≤ N') (hr : k₀ + rS < r) (hkN : k₀ ≤ N') (ht : 0 < t)
    {κ' : Sp E (N' + 1) ≃ₗ[E] Sp E (N' + 1)} (hκ' : κ' ∈ GLint E (N' + 1) P) {H' : GL (Fin (N' + 1)) (𝓞 E ⧸ P.asIdeal)}
    (hH' : H' ∈ HJsym (𝓞 E ⧸ P.asIdeal) (N' + 1) k₀ r t m rS hrN)
    (hA : ∀ p : Fin N', (H' : Matrix (Fin (N' + 1)) (Fin (N' + 1)) (𝓞 E ⧸ P.asIdeal)) (Fin.castSucc p) (Fin.last N') = 0)
    (hA' : ∀ p : Fin N', ((H'⁻¹ : GL (Fin (N' + 1)) (𝓞 E ⧸ P.asIdeal)) : Matrix (Fin (N' + 1)) (Fin (N' + 1)) (𝓞 E ⧸ P.asIdeal))
      (Fin.castSucc p) (Fin.last N') = 0)
    (hred : ∀ x ∈ stdAt E (N' + 1) P, redV P (κ' x) = (H'⁻¹).1.mulVec (redV P x)) :
    ∃ γ : Sp E N' ≃ₗ[E] Sp E N', γ ∈ GLint E N' P ∧ γ ∈ LocE.JGsym P q k₀ rS r t N' 0 ∧
      (∀ x ∈ stdAt E N' P, redV P (γ x) = ((ctlTLGL H' hA hA')⁻¹).1.mulVec (redV P x)) ∧
      (∀ p l, p < N' → l < N' → ∃ d, IntAt P d ∧
        Loc.atN (κ'.symm.toLinearMap (Loc.eN E (N' + 1) l)) p = Loc.atN (γ.symm.toLinearMap (Loc.eN E N' l)) p + (q : E) * d) ∧
      (∀ p, p < N' → ∃ d, IntAt P d ∧ Loc.atN (κ'.symm.toLinearMap (Loc.eN E (N' + 1) N')) p = (q : E) * d) := by sorry
