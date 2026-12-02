-- Prove2me | solution 1 for sudoku16_xor_panel_catalogue_masks_45056_47103
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:47:57.231205+00:00
-- url     : https://prove2.me/submissions/76e1265f-f60f-4e4e-8661-d8092d5acf82

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

private theorem verified0 : sudoku16_xor_panel_catalogue_scan 6 45056=true := by decide +kernel
private theorem verified1 : sudoku16_xor_panel_catalogue_scan 6 45120=true := by decide +kernel
private theorem verified2 : sudoku16_xor_panel_catalogue_scan 6 45184=true := by decide +kernel
private theorem verified3 : sudoku16_xor_panel_catalogue_scan 6 45248=true := by decide +kernel
private theorem verified4 : sudoku16_xor_panel_catalogue_scan 6 45312=true := by decide +kernel
private theorem verified5 : sudoku16_xor_panel_catalogue_scan 6 45376=true := by decide +kernel
private theorem verified6 : sudoku16_xor_panel_catalogue_scan 6 45440=true := by decide +kernel
private theorem verified7 : sudoku16_xor_panel_catalogue_scan 6 45504=true := by decide +kernel
private theorem verified8 : sudoku16_xor_panel_catalogue_scan 6 45568=true := by decide +kernel
private theorem verified9 : sudoku16_xor_panel_catalogue_scan 6 45632=true := by decide +kernel
private theorem verified10 : sudoku16_xor_panel_catalogue_scan 6 45696=true := by decide +kernel
private theorem verified11 : sudoku16_xor_panel_catalogue_scan 6 45760=true := by decide +kernel
private theorem verified12 : sudoku16_xor_panel_catalogue_scan 6 45824=true := by decide +kernel
private theorem verified13 : sudoku16_xor_panel_catalogue_scan 6 45888=true := by decide +kernel
private theorem verified14 : sudoku16_xor_panel_catalogue_scan 6 45952=true := by decide +kernel
private theorem verified15 : sudoku16_xor_panel_catalogue_scan 6 46016=true := by decide +kernel
private theorem verified16 : sudoku16_xor_panel_catalogue_scan 6 46080=true := by decide +kernel
private theorem verified17 : sudoku16_xor_panel_catalogue_scan 6 46144=true := by decide +kernel
private theorem verified18 : sudoku16_xor_panel_catalogue_scan 6 46208=true := by decide +kernel
private theorem verified19 : sudoku16_xor_panel_catalogue_scan 6 46272=true := by decide +kernel
private theorem verified20 : sudoku16_xor_panel_catalogue_scan 6 46336=true := by decide +kernel
private theorem verified21 : sudoku16_xor_panel_catalogue_scan 6 46400=true := by decide +kernel
private theorem verified22 : sudoku16_xor_panel_catalogue_scan 6 46464=true := by decide +kernel
private theorem verified23 : sudoku16_xor_panel_catalogue_scan 6 46528=true := by decide +kernel
private theorem verified24 : sudoku16_xor_panel_catalogue_scan 6 46592=true := by decide +kernel
private theorem verified25 : sudoku16_xor_panel_catalogue_scan 6 46656=true := by decide +kernel
private theorem verified26 : sudoku16_xor_panel_catalogue_scan 6 46720=true := by decide +kernel
private theorem verified27 : sudoku16_xor_panel_catalogue_scan 6 46784=true := by decide +kernel
private theorem verified28 : sudoku16_xor_panel_catalogue_scan 6 46848=true := by decide +kernel
private theorem verified29 : sudoku16_xor_panel_catalogue_scan 6 46912=true := by decide +kernel
private theorem verified30 : sudoku16_xor_panel_catalogue_scan 6 46976=true := by decide +kernel
private theorem verified31 : sudoku16_xor_panel_catalogue_scan 6 47040=true := by decide +kernel
theorem solution : sudoku16_xor_panel_catalogue_scan 11 45056=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified0,verified1⟩),(Bool.and_eq_true_iff.mpr ⟨verified2,verified3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified4,verified5⟩),(Bool.and_eq_true_iff.mpr ⟨verified6,verified7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified8,verified9⟩),(Bool.and_eq_true_iff.mpr ⟨verified10,verified11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified12,verified13⟩),(Bool.and_eq_true_iff.mpr ⟨verified14,verified15⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified16,verified17⟩),(Bool.and_eq_true_iff.mpr ⟨verified18,verified19⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified20,verified21⟩),(Bool.and_eq_true_iff.mpr ⟨verified22,verified23⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified24,verified25⟩),(Bool.and_eq_true_iff.mpr ⟨verified26,verified27⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified28,verified29⟩),(Bool.and_eq_true_iff.mpr ⟨verified30,verified31⟩)⟩)⟩)⟩)⟩)
#print axioms solution
