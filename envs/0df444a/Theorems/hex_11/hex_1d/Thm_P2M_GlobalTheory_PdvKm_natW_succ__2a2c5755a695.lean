-- Prove2me | Theorems.hex_11.hex_1d.Thm_P2M_GlobalTheory_PdvKm_natW_succ__2a2c5755a695
-- name    : P2M_GlobalTheory_PdvKm_natW_succ__2a2c5755a695
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:56:43.442823+00:00
-- url     : https://prove2.me/theorems/111df233-98d1-545b-8161-c74668d5af45
-- title:
--   P2 M Global Theory Pdv Km nat W succ  2a2c5755a695: P2 M Global Theory Pdv Km nat W succ  2a2c5755a695
-- statement:
--   The P2 M Global Theory Pdv Km nat W succ  2a2c5755a695 construction uses the P2 M Global Theory Pdv Km nat W succ  2a2c5755a695 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/KernelRationalReferenceTuple.lean#L346-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/KernelRationalReferenceTuple.lean#L346-L410

import Mathlib
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_0f.hex_07.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelRationalReferenceTuple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.PdvKm
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions Formalism.L2.Ker
variable {D : D7}

theorem P2M_GlobalTheory_PdvKm_natW_succ__2a2c5755a695 (hA : ∀ u i τ, i < D.R.m → Antitone (nuT D u i τ)) (u : D.what₂.Word) (μ : D.what₂.Tup) (i : ℕ) (hi : i < D.R.m)
    (τ : D.what₂.Tau) (r : Fin (D.R.N (i + 1))) :
    (lam hA u (i + 1) τ).natW r = extNu (D.R.N (i + 1)) (fun τ r => (lam hA u i τ).natW r + nn D u i τ) τ r := by sorry

alias «GlobalTheory».«PdvKm».«natW_succ'» := P2M_GlobalTheory_PdvKm_natW_succ__2a2c5755a695
