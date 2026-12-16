-- Prove2me | Theorems.hex_1d.hex_e6.Thm_GlobalTheory_Mem_Col2_AdT_ReadBad_int_of_pts
-- name    : GlobalTheory.Mem.Col2.AdT.ReadBad.int_of_pts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-11T06:43:33.060193+00:00
-- url     : https://prove2.me/theorems/1de64588-08fb-5151-ae7b-e52344be31d6
-- title:
--   Read Bad: int of pts
-- statement:
--   The Read Bad construction uses the int of pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelElementAtBadPrimesIntegralAndNear.lean#L18-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelElementAtBadPrimesIntegralAndNear.lean#L18-L54

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_39.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceBadPrimeIffCompletion
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Definitions.hex_80.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFrameCharacterMulMovedPoint
import Definitions.hex_f2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelElementAtBadPrimesIntegralAndNear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT GlobalTheory.Mem.Col2.AdT.ReadBad
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
  {hc : Formalism.BasicNotions.CMData F E} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}

theorem GlobalTheory.Mem.Col2.AdT.ReadBad.int_of_pts {g m : GL (Fin n) (AfE F E)} {p : DecoF E n ST SG Q} {h : GLG E n SG} {c : GLQ E n Q}
    (h1 : IsPtOf hc g p) (h2 : IsPtOf hc (g * m) (((1, h, c) : UF E n × GLG E n SG × GLQ E n Q) • p)) (r s : Fin n) :
    (m : Matrix (Fin n) (Fin n) (AfE F E)) r s ∈ Formalism.L2.Herm.intAf F E ∧
      ((m⁻¹ : GL (Fin n) (AfE F E)) : Matrix (Fin n) (Fin n) (AfE F E)) r s ∈ Formalism.L2.Herm.intAf F E := by sorry
