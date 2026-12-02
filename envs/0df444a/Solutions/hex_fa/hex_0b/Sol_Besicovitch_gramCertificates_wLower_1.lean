-- Prove2me | solution 1 for Besicovitch.gramCertificates_wLower_1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:09:46.158386+00:00
-- url     : https://prove2.me/submissions/af74abb2-02bf-4038-8da0-a926ce96fe69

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
    (gramCertificates 1).wLower = 1 / 2 := rfl
end Besicovitch
