-- Prove2me | Theorems.hex_12.hex_73.Thm_Formalism_L2_GlobalTheoryTheory_Br_cT_ext_unitary
-- name    : Formalism.L2.GlobalTheoryTheory.Br.cT_ext_unitary
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:28:02.415031+00:00
-- url     : https://prove2.me/theorems/12732a58-44ce-52d3-b0ab-40940522c80b
-- title:
--   Br: c T ext unitary
-- statement:
--   The Br construction uses the c T ext unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/CTExtUnitary.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/CTExtUnitary.lean#L36-L43

import Definitions.hex_09.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_TilEqLevel
import Definitions.hex_7f.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_DefNOfFact
import Definitions.hex_69.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExistsOnOfPosDef
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_d1.hex_69.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_CTExtUnitary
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

theorem Formalism.L2.GlobalTheoryTheory.Br.cT_ext_unitary {A : Type} [CommRing A] (τ : A →+* A) {N n : ℕ} (I : Matrix (Fin N) (Fin n) A)
    (J : Matrix (Fin N) (Fin N) A) (G : Matrix (Fin N) (Fin N) A) (k : Matrix (Fin n) (Fin n) A)
    (hG : cT τ G * J * G = J) (hE : G * I = I * k) :
    cT τ k * (cT τ I * J * I) * k = cT τ I * J * I := by sorry
