-- Prove2me | solution 1 for GlobalTheory.RowReal.pathLift_row_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:31:11.958642+00:00
-- url     : https://prove2.me/submissions/f1da430b-773c-46e8-93c1-8209b6b54167

import Mathlib
import Definitions.hex_33.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefPerEqGenPer
import Definitions.hex_0a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GenPerMultilinear
import Theorems.hex_5d.hex_c7.Thm_GlobalTheory_RowReal_kerA_right_smul
import Theorems.hex_fb.hex_4d.Thm_GlobalTheory_RowReal_liftA_datum_smul
import Theorems.hex_93.hex_a8.Thm_GlobalTheory_FunObj_liftA_smul
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.RowReal
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowReal
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} (W : G.Weil) (M : Vol G)
namespace GlobalTheory.RowReal
theorem _root_.solution (k : ℕ) (c : ℂ) : ∀ (n : ℕ) (f f'' : ∀ i : Fin n, Sch G (.right i k)) (j0 : Fin n),
    (∀ j, j ≠ j0 → f j = f'' j) → f'' j0 = c • f j0 → ∀ F : Fn G (.grid 0 k),
    liftP W M (rowPath T k n) (rowFam k n f'') F = c • liftP W M (rowPath T k n) (rowFam k n f) F
  | 0, _, _, j0, _, _, _ => j0.elim0
  | n + 1, f, f'', j0, hne, h0, F => by
    change liftA W M (.right n k) (f'' (Fin.last n)) (liftP W M (rowPath T k n) (rowFam k n fun j => f'' j.castSucc) F) =
      c • liftA W M (.right n k) (f (Fin.last n)) (liftP W M (rowPath T k n) (rowFam k n fun j => f j.castSucc) F)
    by_cases hj : j0 = Fin.last n
    · subst hj
      have e1 : (fun j : Fin n => f j.castSucc) = fun j : Fin n => f'' j.castSucc :=
        funext fun j => hne _ (Fin.castSucc_lt_last j).ne
      rw [e1]
      exact liftA_datum_smul W M c (fun g h => by rw [h0]; exact kerA_right_smul W n k c _ g h)
    · obtain ⟨j1, rfl⟩ := Fin.exists_castSucc_eq.2 hj
      have el : f (Fin.last n) = f'' (Fin.last n) := hne _ (Ne.symm hj)
      have ih := solution k c n (fun j => f j.castSucc) (fun j => f'' j.castSucc) j1
        (fun j hj' => hne _ (fun e => hj' (Fin.castSucc_injective _ e))) h0 F
      rw [el, ih]
      exact liftA_smul W M _ _ c _
end GlobalTheory.RowReal
