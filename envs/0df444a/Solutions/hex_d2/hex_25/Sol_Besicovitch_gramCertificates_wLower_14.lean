-- Prove2me | solution 1 for Besicovitch.gramCertificates_wLower_14
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:12:20.425185+00:00
-- url     : https://prove2.me/submissions/16835892-9bbb-4d6e-a0e7-a9d6d29aaf83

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
    (gramCertificates 14).wLower = 3 / 4 := rfl
end Besicovitch
