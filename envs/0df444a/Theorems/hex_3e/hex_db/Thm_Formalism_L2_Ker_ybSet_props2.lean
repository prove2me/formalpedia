-- Prove2me | Theorems.hex_3e.hex_db.Thm_Formalism_L2_Ker_ybSet_props2
-- name    : Formalism.L2.Ker.ybSet_props2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:19:57.907261+00:00
-- url     : https://prove2.me/theorems/3edb8509-94ca-518b-8cf3-7a09258f49a5
-- title:
--   Ker: yb Set props2
-- statement:
--   The Ker construction uses the yb Set props2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/MemGoodPrimesOfNoExceptional.lean#L168-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/MemGoodPrimesOfNoExceptional.lean#L168-L201

import Mathlib
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_d0.hex_de.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivFr
import Definitions.hex_1f.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivGen
import Definitions.hex_42.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivStmt
import Definitions.hex_af.hex_58.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_MemGoodPrimesOfNoExceptional
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
open Classical

theorem Formalism.L2.Ker.ybSet_props2 {n : ℕ} {N : Submodule (𝓞 X.E) (Sp X.E n)} {Y : Set (Sp X.E n)} (hY : Y ∈ ybSet sel mu cst N)
    (w : rowSG Pr sel mu) (hw : w.1 ∈ Pr.vGs) :
    Y.Nonempty ∧ (∀ a ∈ Y, ∀ a' ∈ Y, a - a' ∈ localization₂ w.1.asIdeal N) ∧
      ∀ a ∈ Y, ((qOf w.1 : ℕ) : X.E) • a ∈ localization₂ w.1.asIdeal N := by sorry
