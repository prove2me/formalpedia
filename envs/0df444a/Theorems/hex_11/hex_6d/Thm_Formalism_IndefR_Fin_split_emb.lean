-- Prove2me | Theorems.hex_11.hex_6d.Thm_Formalism_IndefR_Fin_split_emb
-- name    : Formalism.IndefR.Fin.split_emb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:03:38.642631+00:00
-- url     : https://prove2.me/theorems/116d7070-f380-5397-ad61-512849674ae5
-- title:
--   Fin: split emb
-- statement:
--   The Fin construction uses the split emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SplitInt.lean#L21-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SplitInt.lean#L21-L67

import Definitions.hex_f8.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatMod
import Definitions.hex_0e.hex_80.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplit
import Definitions.hex_2c.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitInt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Datum
variable {D : D7}
set_option maxHeartbeats 1600000

theorem Formalism.IndefR.Fin.split_emb {w : HeightOneSpectrum (𝓞 D.host.F)} {e : AE D} (h1 : e * e = e) (h2 : e * cA D e = 0)
    (hs : e + cA D e = phiE w 1) :
    ∃ (s : w.adicCompletion D.host.F) (ι : D.host.E →ₐ[D.host.F] w.adicCompletion D.host.F),
      s * s = algebraMap D.host.F (w.adicCompletion D.host.F) (-(D.host.d : D.host.F)) ∧ ι D.host.sqrtMinusD = s := by sorry
