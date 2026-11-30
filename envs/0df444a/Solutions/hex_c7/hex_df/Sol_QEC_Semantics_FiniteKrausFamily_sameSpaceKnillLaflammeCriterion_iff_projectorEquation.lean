-- Prove2me | solution 1 for QEC.Semantics.FiniteKrausFamily.sameSpaceKnillLaflammeCriterion_iff_projectorEquation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:33:13.790248+00:00
-- url     : https://prove2.me/submissions/bfc0cd91-104e-40fb-b8a4-8e191e6113e4

import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_0b.hex_6c.Def_QEC_Semantics_ErrorCorrection_KnillLaflamme
import Definitions.hex_f9.hex_e0.Def_QEC_Semantics_Channels_KrausKnillLaflamme
import Theorems.hex_72.hex_43.Thm_QEC_Semantics_KnillLaflamme_criterion_iff_projectorEquation


set_option autoImplicit false
universe u v
open QEC
open QEC.Semantics
noncomputable section
open QEC.Semantics.FiniteKrausFamily
variable {ι : Type v} [Fintype ι]
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace Complex H]
    [FiniteQuantumSystem H]
namespace QEC.Semantics.FiniteKrausFamily
theorem _root_.solution
    (E : FiniteKrausFamily ι H H) (C : QuantumCode H) :
    E.sameSpaceKnillLaflammeCriterion C ↔
      KnillLaflammeProjectorEquation C E.sameSpaceErrorSet :=
  KnillLaflamme.criterion_iff_projectorEquation C E.sameSpaceErrorSet
end QEC.Semantics.FiniteKrausFamily
