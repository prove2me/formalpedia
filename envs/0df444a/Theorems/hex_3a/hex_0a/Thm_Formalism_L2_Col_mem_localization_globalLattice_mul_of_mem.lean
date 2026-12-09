-- Prove2me | Theorems.hex_3a.hex_0a.Thm_Formalism_L2_Col_mem_localization_globalLattice_mul_of_mem
-- name    : Formalism.L2.Col.mem_localization_globalLattice_mul_of_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T00:04:46.630137+00:00
-- url     : https://prove2.me/theorems/3a0a487a-97bf-54d3-b575-235656f39d7c
-- title:
--   Col: mem localization global Lattice mul of mem
-- statement:
--   The Col construction uses the mem localization global Lattice mul of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtHeckeLoc.lean#L383-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtHeckeLoc.lean#L383-L396

import Mathlib
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Definitions.hex_32.hex_37.Def_Formalism_LocalToGlobal_Columns_MtHeckeLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] {v : HeightOneSpectrum (𝓞 F)} {Pb : Pl E} (U : MhlUnif Pb) (k : ℕ)

theorem Formalism.L2.Col.mem_localization_globalLattice_mul_of_mem (hov : IsOver v Pb) (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) {z : Fin n → E}
    (hz : z ∈ localization₂ (conjPrime₂ Pb).asIdeal (Formalism.UG.CS.globLat x (stdLat E n))) :
    z ∈ localization₂ (conjPrime₂ Pb).asIdeal (Formalism.UG.CS.globLat (x * ((mhlEta hc n v U.hπ0 k : UAd hc n) :
      GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))) (stdLat E n)) := by sorry
