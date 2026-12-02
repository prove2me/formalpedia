-- Prove2me | solution 1 for sudoku16_xor_panel_catalogue_masks_40960_43007
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:43:44.437643+00:00
-- url     : https://prove2.me/submissions/b3c925be-1c15-4e1b-b572-b552448791f2

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

private theorem verified0 : sudoku16_xor_panel_catalogue_scan 6 40960=true := by decide +kernel
private theorem verified1 : sudoku16_xor_panel_catalogue_scan 6 41024=true := by decide +kernel
private theorem verified2 : sudoku16_xor_panel_catalogue_scan 6 41088=true := by decide +kernel
private theorem verified3 : sudoku16_xor_panel_catalogue_scan 6 41152=true := by decide +kernel
private theorem verified4 : sudoku16_xor_panel_catalogue_scan 6 41216=true := by decide +kernel
private theorem verified5 : sudoku16_xor_panel_catalogue_scan 6 41280=true := by decide +kernel
private theorem verified6 : sudoku16_xor_panel_catalogue_scan 6 41344=true := by decide +kernel
private theorem verified7 : sudoku16_xor_panel_catalogue_scan 6 41408=true := by decide +kernel
private theorem verified8 : sudoku16_xor_panel_catalogue_scan 6 41472=true := by decide +kernel
private theorem verified9 : sudoku16_xor_panel_catalogue_scan 6 41536=true := by decide +kernel
private theorem verified10 : sudoku16_xor_panel_catalogue_scan 6 41600=true := by decide +kernel
private theorem verified11 : sudoku16_xor_panel_catalogue_scan 6 41664=true := by decide +kernel
private theorem verified12 : sudoku16_xor_panel_catalogue_scan 6 41728=true := by decide +kernel
private theorem verified13 : sudoku16_xor_panel_catalogue_scan 6 41792=true := by decide +kernel
private theorem verified14 : sudoku16_xor_panel_catalogue_scan 6 41856=true := by decide +kernel
private theorem verified15 : sudoku16_xor_panel_catalogue_scan 6 41920=true := by decide +kernel
private theorem verified16 : sudoku16_xor_panel_catalogue_scan 6 41984=true := by decide +kernel
private theorem verified17 : sudoku16_xor_panel_catalogue_scan 6 42048=true := by decide +kernel
private theorem verified18 : sudoku16_xor_panel_catalogue_scan 6 42112=true := by decide +kernel
private theorem verified19 : sudoku16_xor_panel_catalogue_scan 6 42176=true := by decide +kernel
private theorem verified20 : sudoku16_xor_panel_catalogue_scan 6 42240=true := by decide +kernel
private theorem verified21 : sudoku16_xor_panel_catalogue_scan 6 42304=true := by decide +kernel
private theorem verified22 : sudoku16_xor_panel_catalogue_scan 6 42368=true := by decide +kernel
private theorem verified23 : sudoku16_xor_panel_catalogue_scan 6 42432=true := by decide +kernel
private theorem verified24 : sudoku16_xor_panel_catalogue_scan 6 42496=true := by decide +kernel
private theorem verified25 : sudoku16_xor_panel_catalogue_scan 6 42560=true := by decide +kernel
private theorem verified26 : sudoku16_xor_panel_catalogue_scan 6 42624=true := by decide +kernel
private theorem verified27 : sudoku16_xor_panel_catalogue_scan 6 42688=true := by decide +kernel
private theorem verified28 : sudoku16_xor_panel_catalogue_scan 6 42752=true := by decide +kernel
private theorem verified29 : sudoku16_xor_panel_catalogue_scan 6 42816=true := by decide +kernel
private theorem verified30 : sudoku16_xor_panel_catalogue_scan 6 42880=true := by decide +kernel
private theorem verified31 : sudoku16_xor_panel_catalogue_scan 6 42944=true := by decide +kernel
theorem solution : sudoku16_xor_panel_catalogue_scan 11 40960=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified0,verified1⟩),(Bool.and_eq_true_iff.mpr ⟨verified2,verified3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified4,verified5⟩),(Bool.and_eq_true_iff.mpr ⟨verified6,verified7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified8,verified9⟩),(Bool.and_eq_true_iff.mpr ⟨verified10,verified11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified12,verified13⟩),(Bool.and_eq_true_iff.mpr ⟨verified14,verified15⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified16,verified17⟩),(Bool.and_eq_true_iff.mpr ⟨verified18,verified19⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified20,verified21⟩),(Bool.and_eq_true_iff.mpr ⟨verified22,verified23⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified24,verified25⟩),(Bool.and_eq_true_iff.mpr ⟨verified26,verified27⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified28,verified29⟩),(Bool.and_eq_true_iff.mpr ⟨verified30,verified31⟩)⟩)⟩)⟩)⟩)
#print axioms solution
