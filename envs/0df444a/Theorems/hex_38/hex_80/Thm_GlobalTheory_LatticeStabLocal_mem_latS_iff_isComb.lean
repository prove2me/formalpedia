-- Prove2me | Theorems.hex_38.hex_80.Thm_GlobalTheory_LatticeStabLocal_mem_latS_iff_isComb
-- name    : GlobalTheory.LatticeStabLocal.mem_latS_iff_isComb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:49:58.460989+00:00
-- url     : https://prove2.me/theorems/38807fbb-ad02-51b2-9696-1a5e7f6ef944
-- title:
--   Lattice Stab Local: mem lat S iff is Comb
-- statement:
--   The Lattice Stab Local construction uses the mem lat S iff is Comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemStabGLAdeleIff.lean#L75-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemStabGLAdeleIff.lean#L75-L96

import Mathlib
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
open GlobalTheory GlobalTheory.LatticeStabLocal
variable {F E : Type} [Field F] [Field E] [NumberField E] [Algebra F E] {n : Type}
  {R : Type} [CommRing R] [Algebra F R] (T : Subring R) (N : Submodule (𝓞 E) (n → E))
  {k : ℕ} (s : Fin k → N)
variable {T N s}

theorem GlobalTheory.LatticeStabLocal.mem_latS_iff_isComb (hs : Submodule.span ℤ (Set.range s) = ⊤) (u : n → E ⊗[F] R) :
    u ∈ latS R (tensInt (F := F) R (intOE E) T) N ↔ IsComb T N s u := by sorry
