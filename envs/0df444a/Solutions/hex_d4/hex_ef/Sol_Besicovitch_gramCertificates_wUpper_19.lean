-- Prove2me | solution 1 for Besicovitch.gramCertificates_wUpper_19
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:13:14.767194+00:00
-- url     : https://prove2.me/submissions/c1391425-9be4-4628-9ee9-088448f839dc

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution :
    (gramCertificates 19).wUpper = 9 / 10 := rfl
end Besicovitch
