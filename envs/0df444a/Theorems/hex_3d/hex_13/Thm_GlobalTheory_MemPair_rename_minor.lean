-- Prove2me | Theorems.hex_3d.hex_13.Thm_GlobalTheory_MemPair_rename_minor
-- name    : GlobalTheory.MemPair.rename_minor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:05:33.617653+00:00
-- url     : https://prove2.me/theorems/3d134dfd-e4d6-5b34-9498-c0d0e3b116ea
-- title:
--   Mem Pair: rename minor
-- statement:
--   The Mem Pair construction uses the rename minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BlockProdMemChartFamilyAtPlacePairs.lean#L212-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BlockProdMemChartFamilyAtPlacePairs.lean#L212-L235

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GapParts
import Definitions.hex_1e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProdDetMemHaO
import Definitions.hex_a6.hex_82.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FlagOfLetterNumberingRowData
import Definitions.hex_f5.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BlockProdMemChartFamilyAtPlacePairs
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemPair
open scoped BigOperators
open Classical Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj GlobalTheory.RowAt
variable {Ty : Type} (r : Ty → ℕ) {Orb : Type} {d : ℕ} (tau : Orb → Fin 2 → ZMod d → Ty)
variable {C : Type} [Field C] {V : VF C} [NeZero d] [Fintype Orb]

theorem GlobalTheory.MemPair.rename_minor {J : Fin 2 → Type} [∀ g, Fintype (J g)] (o : Orb) (X : RowData C V d (Ix r tau o) J)
    (F : RF.Flag X) (h1 : ∀ g a c, (F.en g a c).1 = a) (h2 : ∀ g a c, ((F.en g a c).2 : ℕ) = c)
    {N n : ℕ} (col : Fin N → Fin n) (g : Fin 2) (a : ZMod d) (k : ℕ) (hk : k ≤ r (tau o g a)) (hN : k ≤ N)
    (hr : k ≤ X.rkF g a) :
    MvPolynomial.rename (toLet r tau) (toAll o (MvPolynomial.rename
      (fun x : Fin N × WV (Ix r tau o) => (col x.1, x.2))
        (MvPolynomial.rename (F.letter g a) (minorK C N (X.rkF g a) k)))) =
      (GlobalTheory.CombMinor.cMat (tau o g a) k hk (ind C col k)).det := by sorry
