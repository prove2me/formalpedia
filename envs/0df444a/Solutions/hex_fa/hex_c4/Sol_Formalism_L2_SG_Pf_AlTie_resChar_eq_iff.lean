-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AlTie.resChar_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:29:06.921641+00:00
-- url     : https://prove2.me/submissions/03fb82f0-2aa1-449c-834b-9b2c879365bb

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_a6.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_AFTransport
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTiePl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AlTie
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.AlTie
theorem _root_.solution {F : Type} [Field F] [NumberField F] (p : HeightOneSpectrum (𝓞 F)) {g : ℕ} (hg : g.Prime) :
    Formalism.MainNotions.S.Loc.resChar p = g ↔ ((g : 𝓞 F) ∈ p.asIdeal) := by
  have : p.asIdeal.IsPrime := p.isPrime
  unfold Formalism.MainNotions.S.Loc.resChar
  constructor
  · intro h
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ringChar.spec, h]
  · intro h
    have h0 : ((g : ℕ) : 𝓞 F ⧸ p.asIdeal) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk p.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
      exact h
    rw [ringChar.spec] at h0
    rcases (Nat.dvd_prime hg).1 h0 with h1 | h1
    · exfalso
      have h2 : ((1 : ℕ) : 𝓞 F ⧸ p.asIdeal) = 0 := by rw [ringChar.spec, h1]
      rw [Nat.cast_one] at h2
      exact one_ne_zero h2
    · exact h1
end Formalism.L2.SG.Pf.AlTie
