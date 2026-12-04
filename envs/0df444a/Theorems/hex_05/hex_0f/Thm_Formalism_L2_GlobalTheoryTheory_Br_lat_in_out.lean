-- Prove2me | Theorems.hex_05.hex_0f.Thm_Formalism_L2_GlobalTheoryTheory_Br_lat_in_out
-- name    : Formalism.L2.GlobalTheoryTheory.Br.lat_in_out
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:28:16.505597+00:00
-- url     : https://prove2.me/theorems/050f97ec-49a7-593e-a2dc-b9046aef1d06
-- title:
--   Br: lat in out
-- statement:
--   The Br construction uses the lat in out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/CTExtUnitary.lean#L80-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/CTExtUnitary.lean#L80-L100

import Definitions.hex_09.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_TilEqLevel
import Definitions.hex_7f.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_DefNOfFact
import Definitions.hex_69.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExistsOnOfPosDef
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_d1.hex_69.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_CTExtUnitary
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField Formalism.UG Matrix
open scoped TensorProduct
open IsDedekindDomain
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}

theorem Formalism.L2.GlobalTheoryTheory.Br.lat_in_out (Tf : FormsTiedSym D u Ch chOf) (P : Matrix (Fin (D.R.N D.R.m - 1)) (Fin (D.R.N D.R.m)) D.host.E)
    (hP1 : P * iXm D = 1) (hPz : P *ᵥ Tf.til.z0 = 0) :
    (∀ x ∈ Tf.clsP.lev.Lb, iXm D *ᵥ x ∈ (Tf.cls D.R.m le_rfl (Or.inr rfl)).lev.Lb) ∧
    (∀ y ∈ (Tf.cls D.R.m le_rfl (Or.inr rfl)).lev.Lb, P *ᵥ y ∈ Tf.clsP.lev.Lb) := by sorry
